import AIRLean.Prove.RunSemCore

/-!
# Prove mode thread exploration: scatter, private memory, bulk ops, and `simdgroup_matrix`
-/

namespace AIRLean.Prove
open AIRLean.Symb AIRLean.IR AIRLean.Sem AIRLean.Sem.Eval
open AIRLean.Sem.Group (Loc MTh kstep writeN)

section Explore
variable {M : Type} [Inhabited M] {c : Code} {p : Eval.Prog} {L : Launch}
variable {init : Loc → DM Arg} {tg : Loc → Bool} {m0 : Loc → UInt8} {shared : Std.HashMap Loc Arg}
variable {stop : Option (Nat × Nat × Nat)}

/-- `storeBytes` matches `bytesOf` for a scalar int or float. -/
theorem storeBytes_ok {ty : Ty} {v : SV} {n : Nat} {mk : Arg → DM SV} {d d' : Dag} {bs : Array Arg}
    (hsc : scalarOf ty = some (n, mk)) (h : (storeBytes ty v n).run d = .ok (bs, d')) :
    ∃ aw x, ((∃ w, ty = .int w ∧ v = .int w x ∧ aw = w ∧ 0 < w ∧ w ≤ 64 ∧ n = (w + 7) / 8) ∨
      (∃ k, ty = .float k ∧ v = .flt k x ∧ aw = k.bits ∧ k ≠ .double ∧ n = k.bits / 8)) ∧
      (bytesOf aw n x).run d = .ok (bs, d') := by
  unfold storeBytes at h
  split at h
  · rename_i w w' x
    split at h
    rotate_left; · exact (DM.throw_ok h).elim
    rename_i hww
    have hw' : w = w' := by simpa using hww
    subst hw'
    simp only [scalarOf] at hsc
    split at hsc
    rotate_left; · cases hsc
    rename_i hokw
    simp only [Option.some.injEq, Prod.mk.injEq] at hsc
    simp only [okW, Bool.and_eq_true, decide_eq_true_eq] at hokw
    exact ⟨w, x, .inl ⟨w, rfl, rfl, rfl, hokw.1, hokw.2, hsc.1.symm⟩, h⟩
  · rename_i k k' x
    split at h
    rotate_left; · exact (DM.throw_ok h).elim
    rename_i hkk
    have hk' : k = k' := by
      cases k <;> cases k' <;> first | rfl | exact absurd hkk (by decide)
    subst hk'
    simp only [scalarOf] at hsc
    split at hsc
    · cases hsc
    rename_i hkd
    simp only [Option.some.injEq, Prod.mk.injEq] at hsc
    exact ⟨k.bits, x, .inr ⟨k, rfl, rfl, rfl,
      fun hk => by subst hk; exact absurd hkd (by decide), hsc.1.symm⟩, h⟩
  · exact (DM.throw_ok h).elim

theorem sloc_mul_inj {as al j1 j2 n i1 i2 : Nat} (hi1 : i1 < n) (hi2 : i2 < n)
    (h : sloc as al (j1 * n) i1 = sloc as al (j2 * n) i2) : j1 = j2 ∧ i1 = i2 := by
  simp only [sloc, Loc.mk.injEq, true_and] at h
  have hdiv : (n * j1 + i1) / n = (n * j2 + i2) / n := by
    rw [Nat.mul_comm n j1, Nat.mul_comm n j2, h]
  have hmod : (n * j1 + i1) % n = (n * j2 + i2) % n := by
    rw [Nat.mul_comm n j1, Nat.mul_comm n j2, h]
  have hn : 0 < n := by omega
  rw [Nat.mul_add_div hn, Nat.mul_add_div hn, Nat.div_eq_of_lt hi1, Nat.div_eq_of_lt hi2] at hdiv
  rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt hi2] at hmod
  omega

/-- State invariant during `scatterStore` for elements `0 ..< jDone` and bytes `0 ..< iDone` of
element `jDone`. -/
def ScInv (m0 : Loc → UInt8) (tg : Loc → Bool) (shared : Std.HashMap Loc Arg) (pa : Path)
    (bs : Array Arg) (as al n cnt : Nat) (Hit : (Nat → PBV) → Nat → Prop)
    (done : Nat → Nat → Prop) (st : Std.HashMap Loc Arg × Array Loc × Std.HashMap Loc Arg)
    (d : Dag) : Prop :=
  (∀ l ∈ pa.worder, l ∈ st.2.1) ∧
  (WInv pa → (∀ j i, done j i → sloc as al (j * n) i ∈ st.2.1) ∧
    ∀ l, l ∈ st.2.1 ↔ st.1.contains l) ∧
  ∀ V mf, d.Cons V m0 mf →
    (∀ l, holds V (pa.wcond.getD l (.imm 0)) → holds V (st.2.2.getD l (.imm 0))) ∧
    ∀ j0 < cnt, Hit V j0 → (∀ j < cnt, j ≠ j0 → ¬ Hit V j) →
      (∀ i < n, done j0 i → holds V (st.2.2.getD (sloc as al (j0 * n) i) (.imm 0))) ∧
      ∀ Mm, MemOK V m0 tg (PView pa shared) Mm →
        (∀ i < n, done j0 i → ∃ a, st.1.get? (sloc as al (j0 * n) i) = some a ∧
          (a.val V 8).toNat = (bs[i]!.val V 8).toNat) ∧
        (∀ l, (∀ i < n, done j0 i → l ≠ sloc as al (j0 * n) i) →
          match st.1.get? l <|> shared.get? l with
          | some a => (Mm l).toNat = (a.val V 8).toNat
          | none => tg l = false → Mm l = m0 l)

theorem scInv_mono {pa : Path} {bs : Array Arg} {as al n cnt : Nat}
    {Hit : (Nat → PBV) → Nat → Prop} {done : Nat → Nat → Prop}
    {st : Std.HashMap Loc Arg × Array Loc × Std.HashMap Loc Arg} {d d' : Dag}
    (hp : ScInv m0 tg shared pa bs as al n cnt Hit done st d) (hs : d.Sub d') :
    ScInv m0 tg shared pa bs as al n cnt Hit done st d' :=
  ⟨hp.1, hp.2.1, fun V mf hc => hp.2.2 V mf (hc.mono hs)⟩

theorem scatterByte_ok (hinit : InitOK init tg m0) {pa : Path} {bs : Array Arg}
    {as al j n cnt : Nat} {hj : Arg} {Hit : (Nat → PBV) → Nat → Prop}
    {done : Nat → Nat → Prop} {st st' : Std.HashMap Loc Arg × Array Loc × Std.HashMap Loc Arg}
    {d d' : Dag} {i : Nat} (hjlt : j < cnt) (hilt : i < n)
    (hhj : ∀ V mf, d.Cons V m0 mf → (holds V hj ↔ Hit V j))
    (hfresh : ∀ j' i', done j' i' → j' < cnt → i' < n → ¬ (j' = j ∧ i' = i))
    (hp : ScInv m0 tg shared pa bs as al n cnt Hit done st d)
    (h : (scatterByte shared init pa bs as al j n hj st i).run d = .ok (st', d')) :
    d.Sub d' ∧ ScInv m0 tg shared pa bs as al n cnt Hit
      (fun j' i' => done j' i' ∨ (j' = j ∧ i' = i)) st' d' := by
  obtain ⟨w, wo, wc⟩ := st
  unfold scatterByte at h
  obtain ⟨old, d1, h1, h⟩ := DM.bind_ok h
  obtain ⟨nv, d2, h2, h⟩ := DM.bind_ok h
  obtain ⟨s1, v1⟩ := byte_val hinit h1
  obtain ⟨s2, v2⟩ := ite_val (DM.dm_ok h2)
  have hnc : ∃ nc, st' = (w.insert (sloc as al (j * n) i) nv,
        if w.contains (sloc as al (j * n) i) then wo
        else wo.push (sloc as al (j * n) i),
        wc.insert (sloc as al (j * n) i) nc) ∧
      d2.Sub d' ∧ ∀ V mf, d'.Cons V m0 mf →
        (holds V nc ↔ holds V (wc.getD (sloc as al (j * n) i) (.imm 0)) ∨ holds V hj) := by
    dsimp only at h
    split at h
    · rename_i prev hprev
      obtain ⟨nc, d3, h3, hp⟩ := DM.bind_ok h
      obtain ⟨rfl, rfl⟩ := DM.pure_ok hp
      obtain ⟨s3, v3⟩ := or1_val (DM.dm_ok h3)
      change wc.get? (sloc as al (j * n) i) = some prev at hprev
      refine ⟨nc, rfl, s3, fun V mf hc => ?_⟩
      rw [v3 V m0 mf hc, getD_of_get? hprev]
    · rename_i hnone
      obtain ⟨nc, d3, h3, hp⟩ := DM.bind_ok h
      obtain ⟨rfl, rfl⟩ := DM.pure_ok h3
      obtain ⟨rfl, rfl⟩ := DM.pure_ok hp
      change wc.get? (sloc as al (j * n) i) = none at hnone
      refine ⟨nc, rfl, Dag.Sub.refl _, fun V mf _ => ?_⟩
      rw [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?, hnone]
      simp [not_holds_imm0 V]
  obtain ⟨nc, rfl, s3, v3⟩ := hnc
  have s13 : d.Sub d' := s1.trans (s2.trans s3)
  have hl_eq : ({ space := as, alloc := al, off := j * n + i } : Loc) = sloc as al (j * n) i := rfl
  rw [hl_eq] at v1
  obtain ⟨hp1, hp2, hp3⟩ := hp
  refine ⟨s13, fun l hl => ?_, fun hwinv => ?_, fun V mf hc => ?_⟩
  · have := hp1 l hl
    split
    · exact this
    · exact Array.mem_push_of_mem _ this
  · obtain ⟨ha, hb⟩ := hp2 hwinv
    refine ⟨fun j' i' hd => ?_, fun l => ?_⟩
    · rcases hd with hd | ⟨rfl, rfl⟩
      · have := ha j' i' hd
        split
        · exact this
        · exact Array.mem_push_of_mem _ this
      · split
        · rename_i hc'; exact (hb _).mpr hc'
        · exact Array.mem_push_self
    · rw [Std.HashMap.contains_insert]
      split
      · rename_i hc'; rw [hb l]
        by_cases e : sloc as al (j * n) i = l
        · subst e; simp [hc']
        · simp [e]
      · rename_i hc'; rw [Array.mem_push, hb l]
        by_cases e : sloc as al (j * n) i = l
        · subst e; simp
        · have e' : ¬ l = sloc as al (j * n) i := fun h => e h.symm
          simp [e, e']
  · have hc0 := hc.mono s13
    have hc1 := hc.mono (s2.trans s3)
    have hc2 := hc.mono s3
    obtain ⟨hwm, hsel⟩ := hp3 V mf hc0
    have hhjV : holds V hj ↔ Hit V j := hhj V mf hc0
    refine ⟨fun l hl => ?_, fun j0 hj0 hhit0 huniq => ?_⟩
    · by_cases el : l = sloc as al (j * n) i
      · subst el
        rw [getD_of_get? (v := nc) (by simp)]
        exact (v3 V mf hc).mpr (.inl (hwm _ hl))
      · have hne : (sloc as al (j * n) i == l) = false := by
          simp only [beq_eq_false_iff_ne]; exact fun e => el e.symm
        rw [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?,
          Std.HashMap.get?_insert, hne]
        simpa [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?] using hwm l hl
    · obtain ⟨hwc0, hmem0⟩ := hsel j0 hj0 hhit0 huniq
      refine ⟨fun i' hi' hd => ?_, fun Mm hm => ?_⟩
      · rcases hd with hd | ⟨rfl, rfl⟩
        · by_cases el : sloc as al (j0 * n) i' = sloc as al (j * n) i
          · rw [el, getD_of_get? (v := nc) (by simp)]
            exact (v3 V mf hc).mpr (.inl (el ▸ hwc0 i' hi' hd))
          · have hne : (sloc as al (j * n) i == sloc as al (j0 * n) i') = false := by
              simp only [beq_eq_false_iff_ne]; exact fun e => el e.symm
            rw [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?,
              Std.HashMap.get?_insert, hne]
            simpa [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?] using hwc0 i' hi' hd
        · rw [getD_of_get? (v := nc) (by simp)]
          exact (v3 V mf hc).mpr (.inr (hhjV.mpr hhit0))
      · obtain ⟨hmHit, hmOff⟩ := hmem0 Mm hm
        refine ⟨fun i' hi' hd => ?_, fun l hl => ?_⟩
        · rcases hd with hd | ⟨rfl, rfl⟩
          · obtain ⟨a, ha, hv⟩ := hmHit i' hi' hd
            have hne : sloc as al (j * n) i ≠ sloc as al (j0 * n) i' := fun e => by
              obtain ⟨rfl, rfl⟩ := sloc_mul_inj hilt hi' e
              exact hfresh j i hd hj0 hi' ⟨rfl, rfl⟩
            refine ⟨a, ?_, hv⟩
            rw [Std.HashMap.get?_insert, show (sloc as al (j * n) i == sloc as al (j0 * n) i') = false by
              simp only [beq_eq_false_iff_ne]; exact hne]
            exact ha
          · refine ⟨nv, by simp, ?_⟩
            have htrue : (hj.val V 1).getLsbD 0 = true := hhjV.mpr hhit0
            rw [v2 V m0 mf hc2, htrue]; simp
        · by_cases el : l = sloc as al (j * n) i
          · subst el
            have hneJ : j ≠ j0 := by
              rintro rfl
              exact hl i hilt (.inr ⟨rfl, rfl⟩) rfl
            have hfalse : (hj.val V 1).getLsbD 0 = false := by
              have : ¬ holds V hj := fun h => huniq j hjlt hneJ (hhjV.mp h)
              simpa [holds] using this
            have hget : (w.insert (sloc as al (j * n) i) nv).get? (sloc as al (j * n) i) = some nv := by
              simp
            simp only [HOrElse.hOrElse, OrElse.orElse, Option.orElse, hget]
            rw [v2 V m0 mf hc2, hfalse]; simp only [Bool.cond_false]
            exact v1 V mf hc1 Mm hm
          · have hne : (sloc as al (j * n) i == l) = false := by
              simp only [beq_eq_false_iff_ne]; exact fun e => el e.symm
            rw [Std.HashMap.get?_insert, hne]
            exact hmOff l fun i' hi' hd => hl i' hi' (.inl hd)

theorem scatterStore_ok (hinit : InitOK init tg m0) {pa : Path} {bs : Array Arg}
    {as al n cnt : Nat} {hitOf : Nat → DM Arg} (Hit : (Nat → PBV) → Nat → Prop)
    {d d' : Dag} {w : Std.HashMap Loc Arg} {wo : Array Loc} {wc : Std.HashMap Loc Arg}
    (hh : ∀ j d a d', (hitOf j).run d = .ok (a, d') → d.Sub d' ∧
      ∀ V m0 mf, d'.Cons V m0 mf → (holds V a ↔ Hit V j))
    (hs : (scatterStore shared init pa bs as al n cnt hitOf).run d = .ok ((w, wo, wc), d')) :
    d.Sub d' ∧
    ScInv m0 tg shared pa bs as al n cnt Hit (fun j i => j < cnt ∧ i < n) (w, wo, wc) d' := by
  unfold scatterStore at hs
  suffices h : ∀ k (hk : k ≤ cnt) st d1,
      ((List.range k).foldlM (fun st j => do
        let hj ← hitOf j
        (List.range n).foldlM (scatterByte shared init pa bs as al j n hj) st)
        (pa.writes, pa.worder, pa.wcond)).run d = .ok (st, d1) →
      d.Sub d1 ∧ ScInv m0 tg shared pa bs as al n cnt Hit (fun j i => j < k ∧ i < n) st d1 from
    h cnt (Nat.le_refl _) (w, wo, wc) d' hs
  intro k hk
  induction k with
  | zero =>
    intro st d1 h
    simp only [List.range_zero, List.foldlM_nil] at h
    obtain ⟨rfl, rfl⟩ := DM.pure_ok h
    refine ⟨Dag.Sub.refl _, fun _ h => h, fun hw => ⟨fun _ _ hd => by omega, hw⟩,
      fun V mf _ => ⟨fun _ h => h, fun j0 hj0 _ _ => ⟨fun _ _ hd => by omega, fun Mm hm =>
        ⟨fun _ _ hd => by omega, fun l _ => hm l⟩⟩⟩⟩
  | succ k ih =>
    intro st d1 h
    rw [List.range_succ, List.foldlM_append] at h
    obtain ⟨st0, d0, h0, hrest⟩ := DM.bind_ok h
    simp only [List.foldlM_cons, List.foldlM_nil] at hrest
    obtain ⟨s0, hinv0⟩ := ih (by omega) st0 d0 h0
    obtain ⟨st1, d2, hstep, hlast⟩ := DM.bind_ok hrest
    obtain ⟨rfl, rfl⟩ := DM.pure_ok hlast
    obtain ⟨hj, dJ, hhit, hbytes⟩ := DM.bind_ok hstep
    obtain ⟨sJ, vJ⟩ := hh k d0 hj dJ hhit
    have hinvJ := scInv_mono hinv0 sJ
    -- inner induction over `m ≤ n` bytes of element `k`
    have hinner : ∀ m (hm : m ≤ n) stB dB,
        ((List.range m).foldlM (scatterByte shared init pa bs as al k n hj) st0).run dJ =
          .ok (stB, dB) →
        dJ.Sub dB ∧ ScInv m0 tg shared pa bs as al n cnt Hit
          (fun j i => (j < k ∧ i < n) ∨ (j = k ∧ i < m)) stB dB := by
      intro m hm
      induction m with
      | zero =>
        intro stB dB hb
        simp only [List.range_zero, List.foldlM_nil] at hb
        obtain ⟨rfl, rfl⟩ := DM.pure_ok hb
        refine ⟨Dag.Sub.refl _, hinvJ.1, fun hw => ?_, fun V mf hc => ?_⟩
        · obtain ⟨ha, hb⟩ := hinvJ.2.1 hw
          refine ⟨fun j i hd => ?_, hb⟩
          rcases hd with hd | ⟨-, hlt⟩
          · exact ha j i hd
          · omega
        · obtain ⟨hwm, hsel⟩ := hinvJ.2.2 V mf hc
          refine ⟨hwm, fun j0 hj0 hhit0 huniq => ?_⟩
          obtain ⟨hwc0, hmem0⟩ := hsel j0 hj0 hhit0 huniq
          refine ⟨fun i hi hd => ?_, fun Mm hm => ?_⟩
          · rcases hd with hd | ⟨-, hlt⟩
            · exact hwc0 i hi hd
            · omega
          · obtain ⟨h1, h2⟩ := hmem0 Mm hm
            refine ⟨fun i hi hd => ?_, fun l hl => h2 l fun i hi hd => hl i hi (.inl hd)⟩
            rcases hd with hd | ⟨-, hlt⟩
            · exact h1 i hi hd
            · omega
      | succ m ihm =>
        intro stB dB hb
        rw [List.range_succ, List.foldlM_append] at hb
        obtain ⟨stM, dM, hM, hb1⟩ := DM.bind_ok hb
        simp only [List.foldlM_cons, List.foldlM_nil] at hb1
        obtain ⟨sM, hinvM⟩ := ihm (by omega) stM dM hM
        obtain ⟨stB', dB', hstepB, hlastB⟩ := DM.bind_ok hb1
        obtain ⟨rfl, rfl⟩ := DM.pure_ok hlastB
        obtain ⟨sB, hinvB⟩ := scatterByte_ok hinit (by omega) (by omega)
          (fun V mf hc => vJ V m0 mf (hc.mono sM))
          (fun j' i' hd _ _ => by rcases hd with ⟨h1, _⟩ | ⟨_, h2⟩ <;> omega)
          hinvM hstepB
        have hiff : ∀ j i, ((j < k ∧ i < n) ∨ (j = k ∧ i < m)) ∨ (j = k ∧ i = m) ↔
            (j < k ∧ i < n) ∨ (j = k ∧ i < m + 1) := fun j i => by omega
        refine ⟨sM.trans sB, hinvB.1, fun hw => ?_, fun V mf hc => ?_⟩
        · obtain ⟨ha, hb⟩ := hinvB.2.1 hw
          exact ⟨fun j i hd => ha j i ((hiff j i).mpr hd), hb⟩
        · obtain ⟨hwm, hsel⟩ := hinvB.2.2 V mf hc
          refine ⟨hwm, fun j0 hj0 hhit0 huniq => ?_⟩
          obtain ⟨hwc0, hmem0⟩ := hsel j0 hj0 hhit0 huniq
          refine ⟨fun i hi hd => hwc0 i hi ((hiff j0 i).mpr hd), fun Mm hm => ?_⟩
          obtain ⟨h1, h2⟩ := hmem0 Mm hm
          exact ⟨fun i hi hd => h1 i hi ((hiff j0 i).mpr hd),
            fun l hl => h2 l fun i hi hd => hl i hi ((hiff j0 i).mp hd)⟩
    obtain ⟨sB, hinvB⟩ := hinner n (Nat.le_refl _) st d1 hbytes
    refine ⟨s0.trans (sJ.trans sB), hinvB.1, fun hw => ?_, fun V mf hc => ?_⟩
    · obtain ⟨ha, hb⟩ := hinvB.2.1 hw
      exact ⟨fun j i hd => ha j i (by omega), hb⟩
    · obtain ⟨hwm, hsel⟩ := hinvB.2.2 V mf hc
      refine ⟨hwm, fun j0 hj0 hhit0 huniq => ?_⟩
      obtain ⟨hwc0, hmem0⟩ := hsel j0 hj0 hhit0 huniq
      refine ⟨fun i hi hd => hwc0 i hi (by omega), fun Mm hm => ?_⟩
      obtain ⟨h1, h2⟩ := hmem0 Mm hm
      exact ⟨fun i hi hd => h1 i hi (by omega),
        fun l hl => h2 l fun i hi hd => hl i hi (by omega)⟩

/-- `explore` after a symbolic-offset store (scatter). -/
theorem ex_scatter (hc : ProgOK c p) (hcap : 0 < L.cap)
    (hinit : InitOK init tg m0)
    {pa : Path} {d d' d2 d3 d4 d1 : Dag} {ps : Array (Path × PEnd)} {ty : Ty} {v : SV} {offA : Arg}
    {th1 : STh} {obls' more : Array (Arg × String)} {as al n S aw : Nat} {x : Arg}
    {bs : Array Arg} {hitOf : Nat → DM Arg} {w : Std.HashMap Loc Arg} {wo : Array Loc}
    {wc : Std.HashMap Loc Arg} (Hit : (Nat → PBV) → Nat → Prop)
    (hstep : (step c pa.th).run { dag := d, obls := pa.obls } =
      .ok (.store ty v (.ptr as al offA) th1, { dag := d', obls := obls' }))
    (hsteps : ¬ 2 * pa.th.steps > L.cap)
    (hty : (∃ w, ty = .int w ∧ v = .int w x ∧ aw = w ∧ 0 < w ∧ w ≤ 64 ∧ n = (w + 7) / 8) ∨
      (∃ k, ty = .float k ∧ v = .flt k x ∧ aw = k.bits ∧ k ≠ .double ∧ n = k.bits / 8))
    (has : 0 < as) (has3 : as ≤ 3) (hSz : L.sizes.get? (as, al) = some S) (hSn : ¬ S < n)
    (hbs : (bytesOf aw n x).run d' = .ok (bs, d2))
    (hs3 : d2.Sub d3)
    (hh : ∀ j d a d', (hitOf j).run d = .ok (a, d') → d.Sub d' ∧
      ∀ V m0 mf, d'.Cons V m0 mf → (holds V a ↔ Hit V j))
    (hsel : ∀ V mf, d3.Cons V m0 mf → (∀ o ∈ more, holds V o.1) →
      ∃ j0 < S / n, Hit V j0 ∧ (∀ j < S / n, j ≠ j0 → ¬ Hit V j) ∧
        (offA.val V 64).toInt = ((j0 * n : Nat) : Int))
    (hscat : (scatterStore shared init { pa with obls := obls' } bs as al n (S / n) hitOf).run d3 =
      .ok ((w, wo, wc), d4))
    (IH : ExOK M c p L shared tg m0 stop
      { pa with th := th1, obls := obls' ++ more, writes := w, worder := wo, wcond := wc } d4 d1 ps) :
    ExOK M c p L shared tg m0 stop pa d d1 ps := by
  obtain ⟨hsub, hobl⟩ := step_ext hstep
  obtain ⟨hbsz, s2, vbs⟩ := bytesOf_val hbs
  obtain ⟨s4, hsc1, hsc2, hsc3⟩ := scatterStore_ok hinit Hit hh hscat
  have e0 : Ext pa { pa with th := th1, obls := obls' ++ more, writes := w, worder := wo, wcond := wc } :=
    ⟨⟨#[], by simp⟩, fun o h => Array.mem_append.mpr (.inl (hobl o h)), hsc1, fun _ h => h,
      fun _ h => h, fun hw => (hsc2 hw).2⟩
  obtain ⟨s1, hext, hall⟩ := IH
  refine ⟨hsub.trans (s2.trans (hs3.trans (s4.trans s1))),
    fun q hq => ⟨e0.trans (hext q hq).1, (hext q hq).2⟩, fun V mf hV => ?_⟩
  obtain ⟨cov, pw, hwm, fol⟩ := hall V mf hV
  obtain ⟨hwm0, hscV⟩ := hsc3 V mf (hV.mono s1)
  refine ⟨cov, pw, fun q hq l => ⟨fun hl => (hwm q hq l).1 (hwm0 l hl), (hwm q hq l).2⟩,
    fun q hq hpc hob hnf th Mm hth hmem hw hcont => ?_⟩
  have hob_all : ∀ o ∈ obls' ++ more, holds V o.1 := fun o ho => hob o ((hext q hq).1.obls o ho)
  obtain ⟨⟨t', xv, ptrv, alg, line, he, hxv, hpv, hok⟩, hlt⟩ := step_follow hc hcap hstep hsteps
    (s2.trans (hs3.trans (s4.trans s1))) hV
    (fun y hy => hob_all y (Array.mem_append.mpr (.inl hy))) hth
  obtain ⟨j0, hj0, hhit0, huniq, hoff⟩ := hsel V mf (hV.mono (s4.trans s1))
    (fun o ho => hob_all o (Array.mem_append.mpr (.inr ho)))
  simp only [SVOK, hoff] at hpv
  subst hpv
  obtain ⟨hn0, bsC, henc, hsize, hsz, hbyte⟩ := store_enc c.L c.ftz hty hbsz
    (fun i hi => vbs V m0 mf (hV.mono (hs3.trans (s4.trans s1))) i hi) hxv
  have hj0n : j0 * n + n ≤ S := by
    have := Nat.div_mul_le_self S n
    have : (j0 + 1) * n ≤ S / n * n := Nat.mul_le_mul_right n hj0
    rw [Nat.succ_mul] at this; omega
  have hns := GroupLink.next_store (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz)
    L.cap hth.stage hth.spin hth.cap hlt he has has3 (by omega) henc hsz
  have hsr := GroupLink.store_run (nxOf M c p L.cap) (bs := bsC) (by omega)
    ⟨as, al, (((j0 * n : Nat) : Int)).toNat⟩ line
    (GroupEval.resumed { th with t := t', pm := th.pm } none) Mm
  have hg2 : GThOK V th1 (GroupEval.resumed { th with t := t', pm := th.pm } none) :=
    gth_resumed_none hth hok (lane_of_stop hth he (step_lane hstep))
  have hw2 : WInv { pa with th := th1, obls := obls' ++ more, writes := w, worder := wo, wcond := wc } :=
    (hsc2 hw).2
  obtain ⟨hwc_j0, hmem_j0⟩ := hscV j0 hj0 hhit0 huniq
  obtain ⟨hmHit, hmOff⟩ := hmem_j0 Mm hmem
  have hmem2 : MemOK V m0 tg
      (PView { pa with th := th1, obls := obls' ++ more, writes := w, worder := wo, wcond := wc } shared)
      (writeN Mm ⟨as, al, (((j0 * n : Nat) : Int)).toNat⟩ bsC bsC.size) := by
    intro a
    by_cases ha : ∃ i < n, a = sloc as al (j0 * n) i
    · obtain ⟨i, hi, rfl⟩ := ha
      obtain ⟨b, hb, hbv⟩ := hmHit i hi ⟨hj0, hi⟩
      have : PView { pa with th := th1, obls := obls' ++ more, writes := w, worder := wo, wcond := wc }
          shared (sloc as al (j0 * n) i) = some b := by
        simp only [PView]; rw [hb]; rfl
      rw [this]
      simp only
      rw [← loc_add_sloc, GroupLink.writeN_at _ _ _ (by omega), hbyte i hi, hbv]
    · have hne : ∀ i < n, a ≠ sloc as al (j0 * n) i := fun i hi e => ha ⟨i, hi, e⟩
      rw [GroupLink.writeN_off _ _ _ fun i hi e => hne i (by omega) (e.trans (loc_add_sloc ..))]
      exact hmOff a fun i hi _ => hne i hi
  obtain ⟨_, k, x', M', W, R, hst, hW, hR, hB, hM, hun, hend⟩ :=
    fol q hq hpc hob hnf _ _ hg2 hmem2 hw2 hcont
  have hwo : ∀ i < n, sloc as al (j0 * n) i ∈ q.1.worder := fun i hi =>
    (hext q hq).1.worder _ ((hsc2 hw).1 j0 i ⟨hj0, hi⟩)
  refine ⟨fun f hf => ?_, bsC.size + k, x', M',
    fun a => (∃ i < bsC.size, a = (⟨as, al, (((j0 * n : Nat) : Int)).toNat⟩ : Loc).add i) ∨ W a,
    fun a => False ∨ R a, ?_, ?_, ?_, ?_, hM, ?_, hend⟩
  · cases f with
    | zero => omega
    | succ f' =>
      dsimp only [yprog]
      exact GroupLink.go_store (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz)
        L.cap hth.stage hth.spin hth.cap hlt he has has3 (by omega) henc hsz f'
  · unfold nxOf at hst ⊢; rw [hns]; exact GroupLink.Steps.trans _ hsr hst
  · rintro a (⟨i, hi, rfl⟩ | h)
    · rw [loc_add_sloc]
      exact ⟨hwo i (by omega), (hwm q hq _).1 (hwc_j0 i (by omega) ⟨hj0, by omega⟩)⟩
    · exact hW a h
  · rintro a (h | h)
    · exact h.elim
    · exact hR a h
  · rintro a ((⟨i, hi, rfl⟩ | h) | (h | h))
    · exact ⟨S, hSz, by simp [Loc.add]; omega⟩
    · exact hB a (.inl h)
    · exact h.elim
    · exact hB a (.inr h)
  · intro a ha
    rw [hun a ha, GroupLink.writeN_off]
    intro i hi e
    exact ha (e ▸ (loc_add_sloc .. ▸ hwo i (by omega)))

/-- `explore` after a composite symbolic-offset store (scatter via `encodeBytes`). -/
theorem ex_scatter_comp (hc : ProgOK c p) (hcap : 0 < L.cap)
    (hinit : InitOK init tg m0)
    {pa : Path} {d d' d2 d3 d4 d1 : Dag} {ps : Array (Path × PEnd)} {ty : Ty} {v : SV} {offA : Arg}
    {th1 : STh} {obls' more : Array (Arg × String)} {as al n S : Nat}
    {bs : Array Arg} {hitOf : Nat → DM Arg} {w : Std.HashMap Loc Arg} {wo : Array Loc}
    {wc : Std.HashMap Loc Arg} (Hit : (Nat → PBV) → Nat → Prop)
    (hstep : (step c pa.th).run { dag := d, obls := pa.obls } =
      .ok (.store ty v (.ptr as al offA) th1, { dag := d', obls := obls' }))
    (hsteps : ¬ 2 * pa.th.steps > L.cap)
    (hcsz : codecSize c.L ty = some n)
    (has : 0 < as) (has3 : as ≤ 3) (hSz : L.sizes.get? (as, al) = some S) (hSn : ¬ S < n)
    (hbs : (encodeBytes c.L ty v n).run d' = .ok (bs, d2))
    (hs3 : d2.Sub d3)
    (hh : ∀ j d a d', (hitOf j).run d = .ok (a, d') → d.Sub d' ∧
      ∀ V m0 mf, d'.Cons V m0 mf → (holds V a ↔ Hit V j))
    (hsel : ∀ V mf, d3.Cons V m0 mf → (∀ o ∈ more, holds V o.1) →
      ∃ j0 < S / n, Hit V j0 ∧ (∀ j < S / n, j ≠ j0 → ¬ Hit V j) ∧
        (offA.val V 64).toInt = ((j0 * n : Nat) : Int))
    (hscat : (scatterStore shared init { pa with obls := obls' } bs as al n (S / n) hitOf).run d3 =
      .ok ((w, wo, wc), d4))
    (IH : ExOK M c p L shared tg m0 stop
      { pa with th := th1, obls := obls' ++ more, writes := w, worder := wo, wcond := wc } d4 d1 ps) :
    ExOK M c p L shared tg m0 stop pa d d1 ps := by
  obtain ⟨hsub, hobl⟩ := step_ext hstep
  obtain ⟨hn0, -, hnsz⟩ := codecSize_ok c.L c.ftz hcsz
  obtain ⟨hbsz, s2, venc⟩ := encodeBytes_ok_codec c.L c.ftz hnsz.symm hbs
  obtain ⟨s4, hsc1, hsc2, hsc3⟩ := scatterStore_ok hinit Hit hh hscat
  have e0 : Ext pa { pa with th := th1, obls := obls' ++ more, writes := w, worder := wo, wcond := wc } :=
    ⟨⟨#[], by simp⟩, fun o h => Array.mem_append.mpr (.inl (hobl o h)), hsc1, fun _ h => h,
      fun _ h => h, fun hw => (hsc2 hw).2⟩
  obtain ⟨s1, hext, hall⟩ := IH
  refine ⟨hsub.trans (s2.trans (hs3.trans (s4.trans s1))),
    fun q hq => ⟨e0.trans (hext q hq).1, (hext q hq).2⟩, fun V mf hV => ?_⟩
  obtain ⟨cov, pw, hwm, fol⟩ := hall V mf hV
  obtain ⟨hwm0, hscV⟩ := hsc3 V mf (hV.mono s1)
  refine ⟨cov, pw, fun q hq l => ⟨fun hl => (hwm q hq l).1 (hwm0 l hl), (hwm q hq l).2⟩,
    fun q hq hpc hob hnf th Mm hth hmem hw hcont => ?_⟩
  have hob_all : ∀ o ∈ obls' ++ more, holds V o.1 := fun o ho => hob o ((hext q hq).1.obls o ho)
  obtain ⟨⟨t', xv, ptrv, alg, line, he, hxv, hpv, hok⟩, hlt⟩ := step_follow hc hcap hstep hsteps
    (s2.trans (hs3.trans (s4.trans s1))) hV
    (fun y hy => hob_all y (Array.mem_append.mpr (.inl hy))) hth
  obtain ⟨j0, hj0, hhit0, huniq, hoff⟩ := hsel V mf (hV.mono (s4.trans s1))
    (fun o ho => hob_all o (Array.mem_append.mpr (.inr ho)))
  simp only [SVOK, hoff] at hpv
  subst hpv
  obtain ⟨bsC, henc, hsize, hsz, hbyte⟩ := venc V m0 mf (hV.mono (hs3.trans (s4.trans s1))) xv hxv
  have hj0n : j0 * n + n ≤ S := by
    have := Nat.div_mul_le_self S n
    have : (j0 + 1) * n ≤ S / n * n := Nat.mul_le_mul_right n hj0
    rw [Nat.succ_mul] at this; omega
  have hns := GroupLink.next_store (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz)
    L.cap hth.stage hth.spin hth.cap hlt he has has3 (by omega) henc hsz
  have hsr := GroupLink.store_run (nxOf M c p L.cap) (bs := bsC) (by omega)
    ⟨as, al, (((j0 * n : Nat) : Int)).toNat⟩ line
    (GroupEval.resumed { th with t := t', pm := th.pm } none) Mm
  have hg2 : GThOK V th1 (GroupEval.resumed { th with t := t', pm := th.pm } none) :=
    gth_resumed_none hth hok (lane_of_stop hth he (step_lane hstep))
  have hw2 : WInv { pa with th := th1, obls := obls' ++ more, writes := w, worder := wo, wcond := wc } :=
    (hsc2 hw).2
  obtain ⟨hwc_j0, hmem_j0⟩ := hscV j0 hj0 hhit0 huniq
  obtain ⟨hmHit, hmOff⟩ := hmem_j0 Mm hmem
  have hmem2 : MemOK V m0 tg
      (PView { pa with th := th1, obls := obls' ++ more, writes := w, worder := wo, wcond := wc } shared)
      (writeN Mm ⟨as, al, (((j0 * n : Nat) : Int)).toNat⟩ bsC bsC.size) := by
    intro a
    by_cases ha : ∃ i < n, a = sloc as al (j0 * n) i
    · obtain ⟨i, hi, rfl⟩ := ha
      obtain ⟨b, hb, hbv⟩ := hmHit i hi ⟨hj0, hi⟩
      have : PView { pa with th := th1, obls := obls' ++ more, writes := w, worder := wo, wcond := wc }
          shared (sloc as al (j0 * n) i) = some b := by
        simp only [PView]; rw [hb]; rfl
      rw [this]
      simp only
      rw [← loc_add_sloc, GroupLink.writeN_at _ _ _ (by omega), hbyte i hi, hbv]
    · have hne : ∀ i < n, a ≠ sloc as al (j0 * n) i := fun i hi e => ha ⟨i, hi, e⟩
      rw [GroupLink.writeN_off _ _ _ fun i hi e => hne i (by omega) (e.trans (loc_add_sloc ..))]
      exact hmOff a fun i hi _ => hne i hi
  obtain ⟨_, k, x', M', W, R, hst, hW, hR, hB, hM, hun, hend⟩ :=
    fol q hq hpc hob hnf _ _ hg2 hmem2 hw2 hcont
  have hwo : ∀ i < n, sloc as al (j0 * n) i ∈ q.1.worder := fun i hi =>
    (hext q hq).1.worder _ ((hsc2 hw).1 j0 i ⟨hj0, hi⟩)
  refine ⟨fun f hf => ?_, bsC.size + k, x', M',
    fun a => (∃ i < bsC.size, a = (⟨as, al, (((j0 * n : Nat) : Int)).toNat⟩ : Loc).add i) ∨ W a,
    fun a => False ∨ R a, ?_, ?_, ?_, ?_, hM, ?_, hend⟩
  · cases f with
    | zero => omega
    | succ f' =>
      dsimp only [yprog]
      exact GroupLink.go_store (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz)
        L.cap hth.stage hth.spin hth.cap hlt he has has3 (by omega) henc hsz f'
  · unfold nxOf at hst ⊢; rw [hns]; exact GroupLink.Steps.trans _ hsr hst
  · rintro a (⟨i, hi, rfl⟩ | h)
    · rw [loc_add_sloc]
      exact ⟨hwo i (by omega), (hwm q hq _).1 (hwc_j0 i (by omega) ⟨hj0, by omega⟩)⟩
    · exact hW a h
  · rintro a (h | h)
    · exact h.elim
    · exact hR a h
  · rintro a ((⟨i, hi, rfl⟩ | h) | (h | h))
    · exact ⟨S, hSz, by simp [Loc.add]; omega⟩
    · exact hB a (.inl h)
    · exact h.elim
    · exact hB a (.inr h)
  · intro a ha
    rw [hun a ha, GroupLink.writeN_off]
    intro i hi e
    exact ha (e ▸ (loc_add_sloc .. ▸ hwo i (by omega)))

theorem setBytes_eq_set! (sp : SPriv) (al : Nat) (bytes' : Std.HashMap Nat Arg)
    (init' : Std.HashSet Nat)
    (_hlo : sp.base ≤ al) (_hhi : al < sp.base + sp.allocs.size) :
    { sp with allocs := sp.allocs.set! (al - sp.base) { sp.allocs[al - sp.base]! with bytes := bytes', init := init' } } =
      sp.setBytes al bytes' init' := rfl

private theorem leNat_of_fn (f : Nat → UInt8) (n : Nat) :
    GroupLink.leNat ⟨((List.range n).map f).toArray⟩ = leL ((List.range n).map fun i => (f i).toNat) := by
  rw [GroupLink.leNat, leAt_eq]
  congr 1
  apply List.ext_getElem (by simp [ByteArray.size])
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range, Nat.zero_add, get!_eq_data]
  simp at h2
  simp [h2]

theorem priv_foldl_insert (m : Std.HashMap Nat Arg) (o : Nat) (f : Nat → Arg) :
    ∀ n,
      (∀ i < n, ((List.range n).foldl (fun m i => m.insert (o + i) (f i)) m).getD (o + i) (.imm 0) = f i) ∧
      (∀ j, (j < o ∨ o + n ≤ j) →
        ((List.range n).foldl (fun m i => m.insert (o + i) (f i)) m).getD j (.imm 0) = m.getD j (.imm 0))
  | 0 => ⟨fun _ hi => absurd hi (Nat.not_lt_zero _), fun _ _ => rfl⟩
  | n + 1 => by
    obtain ⟨hin, hout⟩ := priv_foldl_insert m o f n
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine ⟨fun i hi => ?_, fun j hj => ?_⟩
    · by_cases hin' : i = n
      · subst hin'
        exact getD_of_get? (v := f i) (by simp)
      · have hne : (o + n == o + i) = false := beq_false_of_ne (by omega)
        rw [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?,
            Std.HashMap.get?_insert, hne]
        simpa [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?] using hin i (by omega)
    · have hne : (o + n == j) = false := beq_false_of_ne (by omega)
      rw [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?,
          Std.HashMap.get?_insert, hne]
      simpa [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?] using hout j (by omega)

theorem priv_foldl_init (s : Std.HashSet Nat) (o : Nat) :
    ∀ n j,
      j ∈ (List.range n).foldl (fun (acc : Std.HashSet Nat) i => acc.insert (o + i)) s →
      (j < o ∨ o + n ≤ j) → j ∈ s
  | 0, _, h, _ => h
  | n + 1, j, h, hord => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        Std.HashSet.mem_insert] at h
    rcases h with heq | hprev
    · exfalso; have := eq_of_beq heq; omega
    · exact priv_foldl_init s o n j hprev (by omega)

theorem privInitObls_ok {init : Std.HashSet Nat} {n cnt : Nat} {hitOf : Nat → DM Arg}
    (Hit : (Nat → PBV) → Nat → Prop) {d d' : Dag} {obls : Array (Arg × String)}
    (hh : ∀ j d a d', (hitOf j).run d = .ok (a, d') → d.Sub d' ∧
      ∀ V m0 mf, d'.Cons V m0 mf → (holds V a ↔ Hit V j))
    (ho : (privInitObls init n cnt hitOf).run d = .ok (obls, d')) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf → (∀ o ∈ obls, holds V o.1) →
      ∀ j < cnt, Hit V j → ∀ i < n, j * n + i ∈ init := by
  have hstep : ∀ (k : Nat) (hk : k ≤ cnt) (acc : Array (Arg × String)) (d1 : Dag),
      ((List.range k).foldlM (fun (obls : Array (Arg × String)) j => do
        if (List.range n).all (fun i => init.contains (j * n + i)) then
          pure obls
        else
          let h ← hitOf j
          let nh ← dm (·.not1 h)
          pure (obls.push (nh, "load of uninitialised private memory"))) #[]).run d = .ok (acc, d1) →
      d.Sub d1 ∧ ∀ V m0 mf, d1.Cons V m0 mf → (∀ o ∈ acc, holds V o.1) →
        ∀ j < k, Hit V j → ∀ i < n, j * n + i ∈ init := by
    intro k hk
    induction k with
    | zero =>
      intro acc d1 h
      simp only [List.range_zero, List.foldlM_nil] at h
      obtain ⟨rfl, rfl⟩ := DM.pure_ok h
      exact ⟨Dag.Sub.refl _, fun _ _ _ _ _ j hj => absurd hj (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro acc d1 h
      rw [List.range_succ, List.foldlM_append] at h
      obtain ⟨acc0, d0, h0, hrest⟩ := DM.bind_ok h
      simp only [List.foldlM_cons, List.foldlM_nil] at hrest
      obtain ⟨s0, v0⟩ := ih (by omega) acc0 d0 h0
      obtain ⟨acc1, d2, h1, hlast⟩ := DM.bind_ok hrest
      obtain ⟨rfl, rfl⟩ := DM.pure_ok hlast
      by_cases hall : (List.range n).all (fun i => init.contains (k * n + i)) = true
      · simp only [hall, ↓reduceIte] at h1
        obtain ⟨rfl, rfl⟩ := DM.pure_ok h1
        refine ⟨s0, fun V m0 mf hc hob j hj hhit i hi => ?_⟩
        by_cases hjk : j = k
        · subst hjk
          rw [List.all_eq_true] at hall
          exact Std.HashSet.contains_iff_mem.mp (hall i (List.mem_range.mpr hi))
        · exact v0 V m0 mf hc hob j (by omega) hhit i hi
      · simp only [hall, ↓reduceIte] at h1
        obtain ⟨hj, dH, hhitM, hrest2⟩ := DM.bind_ok h1
        obtain ⟨nh, dN, hnot, hpure⟩ := DM.bind_ok hrest2
        obtain ⟨rfl, rfl⟩ := DM.pure_ok hpure
        obtain ⟨sH, vH⟩ := hh k d0 hj dH hhitM
        obtain ⟨sN, vN⟩ := not1_val (DM.dm_ok hnot)
        refine ⟨s0.trans (sH.trans sN), fun V m0 mf hc hob j hjlt hhit i hi => ?_⟩
        by_cases hjk : j = k
        · subst hjk
          exfalso
          have hnh : holds V nh := hob (nh, "load of uninitialised private memory") Array.mem_push_self
          have hnot_h : ¬ holds V hj := (vN V m0 mf hc).mp hnh
          exact hnot_h ((vH V m0 mf (hc.mono sN)).mpr hhit)
        · exact v0 V m0 mf (hc.mono (sH.trans sN))
            (fun o ho => hob o (Array.mem_push.mpr (.inl ho))) j (by omega) hhit i hi
  exact hstep cnt (Nat.le_refl _) obls d' ho

theorem priv_load_scalar (L : Layout) (ftz : Bool) {ty : Ty} {n : Nat} {mk : Arg → DM SV}
    (hsc : scalarOf ty = some (n, mk)) {acc : Arg} {d d' : Dag} {sv : SV}
    (hmk : (mk acc).run d = .ok (sv, d')) :
    0 < n ∧ d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf →
      ∀ {sp : SPriv} {pm : Concrete.Priv} (hp : PrivOK V sp pm) {al o : Nat}
        (hlo : sp.base ≤ al) (hhi : al < sp.base + sp.allocs.size)
        (hlv : (sp.allocs[al - sp.base]'(by omega)).live = true)
        (hb : o + n ≤ (sp.allocs[al - sp.base]'(by omega)).size)
        (hinit : ∀ i < n, o + i ∈ (sp.allocs[al - sp.base]'(by omega)).init),
        (acc.val V (8 * n)).toNat = leL ((List.range n).map fun i =>
          (((sp.allocs[al - sp.base]'(by omega)).bytes.getD (o + i) (.imm 0)).val V 8).toNat) →
        ∃ v, (Concrete.ops L ftz).load pm ty (.ptr 0 ⟨al, (o : Int)⟩) none = .ok v ∧ SVOK V sv v := by
  unfold scalarOf at hsc
  split at hsc
  · rename_i w
    split at hsc
    rotate_left; · cases hsc
    rename_i hokw
    simp only [okW, Bool.and_eq_true, decide_eq_true_eq] at hokw
    simp only [Option.some.injEq, Prod.mk.injEq] at hsc
    obtain ⟨rfl, rfl⟩ := hsc
    obtain ⟨r, d1, h1, h2⟩ := DM.bind_ok hmk
    obtain ⟨rfl, rfl⟩ := DM.pure_ok h2
    obtain ⟨s, v⟩ := extract_val (DM.dm_ok h1)
    refine ⟨by omega, s, fun V m0 mf hc sp pm hp al o hlo hhi hlv hb hinit hacc => ?_⟩
    let bs : Array UInt8 := ((List.range ((w + 7) / 8)).map fun i =>
      UInt8.ofNat (((sp.allocs[al - sp.base]'(by omega)).bytes.getD (o + i) (.imm 0)).val V 8).toNat).toArray
    have hbs_sz : bs.size = (w + 7) / 8 := by simp [bs]
    have hbs_at : ∀ i < (w + 7) / 8, (bs[i]!).toNat =
        (((sp.allocs[al - sp.base]'(by omega)).bytes.getD (o + i) (.imm 0)).val V 8).toNat := by
      intro i hi
      rw [getElem!_pos bs i (by omega)]
      simp only [bs, List.getElem_toArray, List.getElem_map, List.getElem_range, UInt8.toNat_ofNat]
      exact Nat.mod_eq_of_lt (BitVec.isLt _)
    have hle : GroupLink.leNat ⟨bs⟩ = (acc.val V (8 * ((w + 7) / 8))).toNat := by
      rw [hacc]
      change GroupLink.leNat ⟨((List.range ((w + 7) / 8)).map fun i =>
        UInt8.ofNat (((sp.allocs[al - sp.base]'(by omega)).bytes.getD (o + i) (.imm 0)).val V 8).toNat).toArray⟩ = _
      rw [leNat_of_fn]
      congr 1
      apply List.ext_getElem (by simp)
      intro i h1' h2'
      simp only [List.getElem_map, List.getElem_range, UInt8.toNat_ofNat]
      exact Nat.mod_eq_of_lt (BitVec.isLt _)
    refine ⟨_, priv_load_int hp L ftz hokw.2 hlo hhi hlv hb hinit hbs_sz hbs_at, ?_⟩
    show Val.int w _ = Val.int w (Int.u64 (r.val V w))
    congr 1
    rw [hle, Int.u64, v V m0 mf hc]
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
  · rename_i k
    split at hsc
    · cases hsc
    rename_i hkd
    simp only [Option.some.injEq, Prod.mk.injEq] at hsc
    obtain ⟨rfl, rfl⟩ := hsc
    obtain ⟨rfl, rfl⟩ := DM.pure_ok hmk
    have hk8 : 8 * (k.bits / 8) = k.bits := by cases k <;> rfl
    have hn0 : 0 < k.bits / 8 := by cases k <;> decide
    refine ⟨hn0, Dag.Sub.refl _, fun V m0 mf _ sp pm hp al o hlo hhi hlv hb hinit hacc => ?_⟩
    let bs : Array UInt8 := ((List.range (k.bits / 8)).map fun i =>
      UInt8.ofNat (((sp.allocs[al - sp.base]'(by omega)).bytes.getD (o + i) (.imm 0)).val V 8).toNat).toArray
    have hbs_sz : bs.size = k.bits / 8 := by simp [bs]
    have hbs_at : ∀ i < k.bits / 8, (bs[i]!).toNat =
        (((sp.allocs[al - sp.base]'(by omega)).bytes.getD (o + i) (.imm 0)).val V 8).toNat := by
      intro i hi
      rw [getElem!_pos bs i (by omega)]
      simp only [bs, List.getElem_toArray, List.getElem_map, List.getElem_range]
      exact Nat.mod_eq_of_lt (BitVec.isLt _)
    have hle : GroupLink.leNat ⟨bs⟩ = (acc.val V k.bits).toNat := by
      rw [← hk8, hacc]
      change GroupLink.leNat ⟨((List.range (k.bits / 8)).map fun i =>
        UInt8.ofNat (((sp.allocs[al - sp.base]'(by omega)).bytes.getD (o + i) (.imm 0)).val V 8).toNat).toArray⟩ = _
      rw [leNat_of_fn]
      congr 1
      apply List.ext_getElem (by simp)
      intro i h1' h2'
      simp only [List.getElem_map, List.getElem_range, UInt8.toNat_ofNat]
      exact Nat.mod_eq_of_lt (BitVec.isLt _)
    refine ⟨_, priv_load_flt hp L ftz hlo hhi hlv hb hinit hbs_sz hbs_at, ?_⟩
    show Val.flt k _ = Val.flt k (Int.u64 (acc.val V k.bits))
    rw [hle]; rfl
  · cases hsc

theorem priv_store_scalar (L : Layout) (ftz : Bool) {V : Nat → PBV} {sp : SPriv} {pm : Concrete.Priv}
    (hp : PrivOK V sp pm) {ty : Ty} {v : SV} {xv : Val} {al o n aw : Nat} {x : Arg}
    (hty : (∃ w, ty = .int w ∧ v = .int w x ∧ aw = w ∧ 0 < w ∧ w ≤ 64 ∧ n = (w + 7) / 8) ∨
      (∃ k, ty = .float k ∧ v = .flt k x ∧ aw = k.bits ∧ k ≠ .double ∧ n = k.bits / 8))
    (hxv : SVOK V v xv)
    (hlo : sp.base ≤ al) (hhi : al < sp.base + sp.allocs.size)
    (hlv : (sp.allocs[al - sp.base]'(by omega)).live = true)
    (hb : o + n ≤ (sp.allocs[al - sp.base]'(by omega)).size)
    {bytes' : Std.HashMap Nat Arg} {init' : Std.HashSet Nat}
    (hin : ∀ i < n, ((bytes'.getD (o + i) (.imm 0)).val V 8).toNat = (x.val V aw).toNat >>> (8 * i) % 2 ^ 8)
    (hout : ∀ j < (sp.allocs[al - sp.base]'(by omega)).size, (j < o ∨ o + n ≤ j) →
      ((bytes'.getD j (.imm 0)).val V 8).toNat = (((sp.allocs[al - sp.base]'(by omega)).bytes.getD j (.imm 0)).val V 8).toNat)
    (hinit_out : ∀ j < (sp.allocs[al - sp.base]'(by omega)).size, (j < o ∨ o + n ≤ j) →
      j ∈ init' → j ∈ (sp.allocs[al - sp.base]'(by omega)).init) :
    ∃ pm', (Concrete.ops L ftz).store pm ty xv (.ptr 0 ⟨al, (o : Int)⟩) none = .ok pm' ∧
      PrivOK V (sp.setBytes al bytes' init') pm' := by
  have hsh : ∀ (a i : Nat), a >>> (8 * i) % 2 ^ 8 = (a / 256 ^ i) % 256 := fun a i => by
    rw [Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ (8 * i) = 256 ^ i by rw [Nat.pow_mul]]
  rcases hty with ⟨w, rfl, rfl, haw, hw0, hw64, rfl⟩ | ⟨k, rfl, rfl, haw, _, rfl⟩
  · subst haw
    have hxv' : xv = .int aw (Int.u64 (x.val V aw)) := hxv
    subst hxv'
    have hpow : 2 ^ aw ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) hw64
    have hu : (Int.u64 (x.val V aw)).toNat = (x.val V aw).toNat := by
      simp only [Int.u64, UInt64.toNat_ofNat']
      exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (BitVec.isLt _) hpow)
    exact priv_store_int hp L ftz hw64 (hu ▸ BitVec.isLt _) hlo hhi hlv hb
      (fun i hi => by rw [hin i hi, hu, hsh]) hout hinit_out
  · subst haw
    have hxv' : xv = .flt k (Int.u64 (x.val V k.bits)) := hxv
    subst hxv'
    have hk64 : k.bits ≤ 64 := by cases k <;> decide
    have hpow : 2 ^ k.bits ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) hk64
    have hu : (Int.u64 (x.val V k.bits)).toNat = (x.val V k.bits).toNat := by
      simp only [Int.u64, UInt64.toNat_ofNat']
      exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (BitVec.isLt _) hpow)
    exact priv_store_flt hp L ftz hlo hhi hlv hb
      (fun i hi => by rw [hin i hi, hu, hsh]) hout hinit_out

/-- `privScatterStore` updates the unique matching element `j0` to `bs` and leaves all other bytes unchanged. -/
theorem privScatterStore_ok {bytes : Std.HashMap Nat Arg} {bs : Array Arg} {n cnt : Nat}
    {hitOf : Nat → DM Arg} (Hit : (Nat → PBV) → Nat → Prop)
    {d d' : Dag} {bytes' : Std.HashMap Nat Arg}
    (hh : ∀ j d a d', (hitOf j).run d = .ok (a, d') → d.Sub d' ∧
      ∀ V m0 mf, d'.Cons V m0 mf → (holds V a ↔ Hit V j))
    (hs : (privScatterStore bytes bs n cnt hitOf).run d = .ok (bytes', d')) :
    d.Sub d' ∧ ∀ V mf, d'.Cons V m0 mf →
      ∀ j0 < cnt, Hit V j0 → (∀ j < cnt, j ≠ j0 → ¬ Hit V j) →
        (∀ i < n, ((bytes'.getD (j0 * n + i) (.imm 0)).val V 8).toNat = (bs[i]!.val V 8).toNat) ∧
        (∀ o, (o < j0 * n ∨ j0 * n + n ≤ o) →
          ((bytes'.getD o (.imm 0)).val V 8).toNat = ((bytes.getD o (.imm 0)).val V 8).toNat) := by
  have hstep : ∀ (k : Nat) (hk : k ≤ cnt) (m : Std.HashMap Nat Arg) (d1 : Dag),
      ((List.range k).foldlM (fun (m : Std.HashMap Nat Arg) j => do
        let hj ← hitOf j
        (List.range n).foldlM (fun (m : Std.HashMap Nat Arg) i => do
          let old := m.getD (j * n + i) (.imm 0)
          let nv ← dm (·.ite 8 hj bs[i]! old)
          pure (m.insert (j * n + i) nv)) m) bytes).run d = .ok (m, d1) →
      d.Sub d1 ∧ ∀ V mf, d1.Cons V m0 mf →
        ∀ j0 < cnt, Hit V j0 → (∀ j < cnt, j ≠ j0 → ¬ Hit V j) →
          (j0 < k → ∀ i < n, ((m.getD (j0 * n + i) (.imm 0)).val V 8).toNat = (bs[i]!.val V 8).toNat) ∧
          (∀ o, (j0 < k → o < j0 * n ∨ j0 * n + n ≤ o) →
            ((m.getD o (.imm 0)).val V 8).toNat = ((bytes.getD o (.imm 0)).val V 8).toNat) := by
    intro k hk
    induction k with
    | zero =>
      intro m d1 h
      simp only [List.range_zero, List.foldlM_nil] at h
      obtain ⟨rfl, rfl⟩ := DM.pure_ok h
      exact ⟨Dag.Sub.refl _, fun _ _ _ _ _ _ _ => ⟨fun h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩⟩
    | succ k ih =>
      intro m d1 h
      rw [List.range_succ, List.foldlM_append] at h
      obtain ⟨m0', d0, h0, hrest⟩ := DM.bind_ok h
      simp only [List.foldlM_cons, List.foldlM_nil] at hrest
      obtain ⟨s0, v0⟩ := ih (by omega) m0' d0 h0
      obtain ⟨m1, d2, h1, hlast⟩ := DM.bind_ok hrest
      obtain ⟨rfl, rfl⟩ := DM.pure_ok hlast
      obtain ⟨hj, dJ, hhit, hbytes⟩ := DM.bind_ok h1
      obtain ⟨sJ, vJ⟩ := hh k d0 hj dJ hhit
      have hinner : ∀ (r : Nat) (hr : r ≤ n) (mB : Std.HashMap Nat Arg) (dB : Dag),
          ((List.range r).foldlM (fun (m : Std.HashMap Nat Arg) i => do
            let old := m.getD (k * n + i) (.imm 0)
            let nv ← dm (·.ite 8 hj bs[i]! old)
            pure (m.insert (k * n + i) nv)) m0').run dJ = .ok (mB, dB) →
          dJ.Sub dB ∧ ∀ V mf, dB.Cons V m0 mf →
            ∀ j0 < cnt, Hit V j0 → (∀ j < cnt, j ≠ j0 → ¬ Hit V j) →
              (∀ i < r, j0 = k → ((mB.getD (k * n + i) (.imm 0)).val V 8).toNat = (bs[i]!.val V 8).toNat) ∧
              (∀ o, (j0 = k → o < k * n ∨ k * n + r ≤ o) →
                ((mB.getD o (.imm 0)).val V 8).toNat = ((m0'.getD o (.imm 0)).val V 8).toNat) := by
        intro r hr
        induction r with
        | zero =>
          intro mB dB hb
          simp only [List.range_zero, List.foldlM_nil] at hb
          obtain ⟨rfl, rfl⟩ := DM.pure_ok hb
          exact ⟨Dag.Sub.refl _, fun _ _ _ _ _ _ _ => ⟨fun _ hi => absurd hi (Nat.not_lt_zero _), fun _ _ => rfl⟩⟩
        | succ r ihr =>
          intro mB dB hb
          rw [List.range_succ, List.foldlM_append] at hb
          obtain ⟨mR, dR, hR, hb1⟩ := DM.bind_ok hb
          simp only [List.foldlM_cons, List.foldlM_nil] at hb1
          obtain ⟨sR, vR⟩ := ihr (by omega) mR dR hR
          obtain ⟨mB', dB', hstepB, hlastB⟩ := DM.bind_ok hb1
          obtain ⟨rfl, rfl⟩ := DM.pure_ok hlastB
          obtain ⟨nv, dN, hite, hpure⟩ := DM.bind_ok hstepB
          obtain ⟨rfl, rfl⟩ := DM.pure_ok hpure
          obtain ⟨sN, vN⟩ := ite_val (DM.dm_ok hite)
          refine ⟨sR.trans sN, fun V mf hc j0 hj0 hhit0 huniq => ?_⟩
          obtain ⟨hinR, houtR⟩ := vR V mf (hc.mono sN) j0 hj0 hhit0 huniq
          have hhjV : holds V hj ↔ Hit V k := vJ V m0 mf (hc.mono (sR.trans sN))
          refine ⟨fun i hi heq => ?_, fun o ho => ?_⟩
          · subst heq
            by_cases hir : i = r
            · subst hir
              rw [getD_of_get? (v := nv) (by simp [Std.HashMap.get?_insert]), vN V m0 mf hc]
              have ht : (hj.val V 1).getLsbD 0 = true := hhjV.mpr hhit0
              simp [ht]
            · have hne : (j0 * n + r == j0 * n + i) = false := beq_false_of_ne (by omega)
              rw [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?,
                  Std.HashMap.get?_insert, hne]
              simpa [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?] using hinR i (by omega) rfl
          · by_cases hoeq : o = k * n + r
            · subst hoeq
              have hne : k ≠ j0 := fun e => by have := ho e.symm; omega
              have hf : (hj.val V 1).getLsbD 0 = false := by
                have : ¬ holds V hj := fun h => huniq k (by omega) hne (hhjV.mp h)
                simpa [holds] using this
              rw [getD_of_get? (v := nv) (by simp [Std.HashMap.get?_insert]), vN V m0 mf hc, hf]
              simp only [Bool.cond_false]
              exact houtR (k * n + r) (fun e => absurd e.symm hne)
            · have hne : (k * n + r == o) = false := beq_false_of_ne (fun e => hoeq e.symm)
              rw [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?,
                  Std.HashMap.get?_insert, hne]
              simpa [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?] using
                houtR o (fun e => by have := ho e; omega)
      obtain ⟨sB, vB⟩ := hinner n (Nat.le_refl _) m d1 hbytes
      refine ⟨s0.trans (sJ.trans sB), fun V mf hc j0 hj0 hhit0 huniq => ?_⟩
      obtain ⟨hin0, hout0⟩ := v0 V mf (hc.mono (sJ.trans sB)) j0 hj0 hhit0 huniq
      obtain ⟨hinB, houtB⟩ := vB V mf hc j0 hj0 hhit0 huniq
      refine ⟨fun hj0k i hi => ?_, fun o ho => ?_⟩
      · by_cases heq : j0 = k
        · subst heq; exact hinB i hi rfl
        · rw [houtB (j0 * n + i) (fun e => absurd e heq)]
          exact hin0 (by omega) i hi
      · by_cases heq : j0 = k
        · subst heq
          rw [houtB o (fun _ => ho (by omega))]
          exact hout0 o (fun h => by omega)
        · rw [houtB o (fun e => absurd e heq)]
          exact hout0 o (fun h => ho (by omega))
  obtain ⟨s, v⟩ := hstep cnt (Nat.le_refl _) bytes' d' hs
  exact ⟨s, fun V mf hc j0 hj0 hhit0 huniq =>
    let r := v V mf hc j0 hj0 hhit0 huniq
    ⟨r.1 hj0, fun o ho => r.2 o (fun _ => ho)⟩⟩

/-- `explore` after a private load (constant or symbolic offset). -/
theorem ex_pload (hc : ProgOK c p) (hcap : 0 < L.cap)
    {pa pl : Path} {d d' dA dB d1 : Dag} {ps : Array (Path × PEnd)} {ty : Ty} {al : Nat}
    {offA : Arg} {dst : Nat} {th1 : STh} {obls' : Array (Arg × String)} {n : Nat}
    {mk : Arg → DM SV} {acc : Arg} {sv : SV}
    (hstep : (step c pa.th).run { dag := d, obls := pa.obls } =
      .ok (.pload ty (.ptr 0 al offA) dst th1, { dag := d', obls := obls' }))
    (hsteps : ¬ 2 * pa.th.steps > L.cap)
    (hsc : scalarOf ty = some (n, mk))
    (hlo : th1.priv.base ≤ al) (hhi : al < th1.priv.base + th1.priv.allocs.size)
    (hlv : (th1.priv.allocs[al - th1.priv.base]'(by omega)).live = true)
    (hdA : d'.Sub dA) (hmk : (mk acc).run dA = .ok (sv, dB))
    (hth : pl.th = { th1 with regs := th1.regs.setIfInBounds dst sv })
    (hcond : pl.conds = pa.conds) (hobl : ∀ o ∈ obls', o ∈ pl.obls)
    (hwr : pl.writes = pa.writes) (hwo : pl.worder = pa.worder) (hwc : pl.wcond = pa.wcond)
    (hrc : pl.rcond = pa.rcond)
    (hrd : ∀ l ∈ pa.reads, l ∈ pl.reads) (hrg : ∀ r ∈ pa.regions, r ∈ pl.regions)
    (hsem : ∀ V mf, d1.Cons V m0 mf → (∀ o ∈ pl.obls, holds V o.1) →
      ∃ o0 : Nat, (offA.val V 64).toInt = o0 ∧
        o0 + n ≤ (th1.priv.allocs[al - th1.priv.base]'(by omega)).size ∧
        (∀ i < n, o0 + i ∈ (th1.priv.allocs[al - th1.priv.base]'(by omega)).init) ∧
        (acc.val V (8 * n)).toNat = leL ((List.range n).map fun i =>
          (((th1.priv.allocs[al - th1.priv.base]'(by omega)).bytes.getD (o0 + i) (.imm 0)).val V 8).toNat))
    (IH : ExOK M c p L shared tg m0 stop pl dB d1 ps) :
    ExOK M c p L shared tg m0 stop pa d d1 ps := by
  obtain ⟨hsub, hobl0⟩ := step_ext hstep
  obtain ⟨hn0, smk, vmk⟩ := priv_load_scalar c.L c.ftz hsc hmk
  have hview : PView pl shared = PView pa shared := by funext l; simp [PView, hwr]
  have e0 : Ext pa pl := by
    refine ⟨⟨#[], by simp [hcond]⟩, fun o h => hobl o (hobl0 o h), by simp [hwo], hrd, hrg,
      fun hw l => ?_⟩
    rw [hwo, hwr]; exact hw l
  obtain ⟨s1, hext, hall⟩ := IH
  refine ⟨hsub.trans (hdA.trans (smk.trans s1)), fun q hq => ⟨e0.trans (hext q hq).1, (hext q hq).2⟩,
    fun V mf hV => ?_⟩
  obtain ⟨cov, pw, hwm, fol⟩ := hall V mf hV
  refine ⟨fun h => cov (fun x hx => h x (hcond ▸ hx)), pw,
    fun q hq l => ⟨fun hl => (hwm q hq l).1 (hwc.symm ▸ hl), fun hl => (hwm q hq l).2 (hrc.symm ▸ hl)⟩,
    fun q hq hpc hob hnf th Mm hth' hmem hw hcont => ?_⟩
  have hobq : ∀ o ∈ pl.obls, holds V o.1 := fun o h => hob o ((hext q hq).1.obls o h)
  obtain ⟨⟨ptr, hp, hpriv, hload⟩, hlt⟩ := step_follow hc hcap hstep hsteps
    (hdA.trans (smk.trans s1)) hV (fun y hy => hobq y (hobl y hy)) hth'
  obtain ⟨o0, hoff, hoS, hinit0, hval⟩ := hsem V mf hV hobq
  simp only [SVOK, hoff] at hp
  subst hp
  obtain ⟨v, hld, hsv⟩ := vmk V m0 mf (hV.mono s1) hpriv hlo hhi hlv hoS hinit0 hval
  obtain ⟨t', he, hok⟩ := hload v sv hld hsv
  have hst := GroupLink.steps_of_next he
  have hn := GroupLink.next_step (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz) L.cap
    hth'.stage hth'.spin hth'.cap hlt he
  have hg2 : GThOK V pl.th { th with t := t', pm := th.pm } :=
    ⟨hth ▸ hok, hth'.stage, hth'.spin, hth'.cap, by rw [hth]; exact lane_of_next hth' he (step_lane hstep)⟩
  have hw2 : WInv pl := by unfold WInv; rw [hwo, hwr]; exact hw
  obtain ⟨hgo', hres⟩ := fol q hq hpc hob hnf { th with t := t', pm := th.pm } Mm hg2 (hview ▸ hmem) hw2 hcont
  refine ⟨fun f hf => ?_, ?_⟩
  · cases f with
    | zero => omega
    | succ f' =>
      dsimp only [yprog] at hgo' ⊢
      rw [GroupLink.go_step (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz) L.cap
        hth'.stage hth'.spin hth'.cap hlt he f', hgo' (f' + 1) (by omega)]
      unfold nxOf; rw [← hn]
  · unfold nxOf at hres ⊢
    rw [hn]; exact hres

/-- `explore` after a private store (constant or symbolic offset). -/
theorem ex_pstore (hc : ProgOK c p) (hcap : 0 < L.cap)
    {pa pl : Path} {d d' dB d1 : Dag} {ps : Array (Path × PEnd)} {ty : Ty} {v : SV} {al : Nat}
    {offA : Arg} {th1 : STh} {obls' : Array (Arg × String)} {n aw : Nat} {x : Arg}
    {bytes' : Std.HashMap Nat Arg} {init' : Std.HashSet Nat}
    (hstep : (step c pa.th).run { dag := d, obls := pa.obls } =
      .ok (.pstore ty v (.ptr 0 al offA) th1, { dag := d', obls := obls' }))
    (hsteps : ¬ 2 * pa.th.steps > L.cap)
    (hty : (∃ w, ty = .int w ∧ v = .int w x ∧ aw = w ∧ 0 < w ∧ w ≤ 64 ∧ n = (w + 7) / 8) ∨
      (∃ k, ty = .float k ∧ v = .flt k x ∧ aw = k.bits ∧ k ≠ .double ∧ n = k.bits / 8))
    (hlo : th1.priv.base ≤ al) (hhi : al < th1.priv.base + th1.priv.allocs.size)
    (hlv : (th1.priv.allocs[al - th1.priv.base]'(by omega)).live = true)
    (hdB : d'.Sub dB)
    (hth : pl.th = { th1 with priv := th1.priv.setBytes al bytes' init' })
    (hcond : pl.conds = pa.conds) (hobl : ∀ o ∈ obls', o ∈ pl.obls)
    (hwr : pl.writes = pa.writes) (hwo : pl.worder = pa.worder) (hwc : pl.wcond = pa.wcond)
    (hrc : pl.rcond = pa.rcond)
    (hrd : ∀ l ∈ pa.reads, l ∈ pl.reads) (hrg : ∀ r ∈ pa.regions, r ∈ pl.regions)
    (hsem : ∀ V mf, d1.Cons V m0 mf → (∀ o ∈ pl.obls, holds V o.1) →
      ∃ o0 : Nat, (offA.val V 64).toInt = o0 ∧
        o0 + n ≤ (th1.priv.allocs[al - th1.priv.base]'(by omega)).size ∧
        (∀ i < n, ((bytes'.getD (o0 + i) (.imm 0)).val V 8).toNat = (x.val V aw).toNat >>> (8 * i) % 2 ^ 8) ∧
        (∀ j < (th1.priv.allocs[al - th1.priv.base]'(by omega)).size, (j < o0 ∨ o0 + n ≤ j) →
          ((bytes'.getD j (.imm 0)).val V 8).toNat =
          (((th1.priv.allocs[al - th1.priv.base]'(by omega)).bytes.getD j (.imm 0)).val V 8).toNat) ∧
        (∀ j < (th1.priv.allocs[al - th1.priv.base]'(by omega)).size, (j < o0 ∨ o0 + n ≤ j) →
          j ∈ init' → j ∈ (th1.priv.allocs[al - th1.priv.base]'(by omega)).init))
    (IH : ExOK M c p L shared tg m0 stop pl dB d1 ps) :
    ExOK M c p L shared tg m0 stop pa d d1 ps := by
  obtain ⟨hsub, hobl0⟩ := step_ext hstep
  have hview : PView pl shared = PView pa shared := by funext l; simp [PView, hwr]
  have e0 : Ext pa pl := by
    refine ⟨⟨#[], by simp [hcond]⟩, fun o h => hobl o (hobl0 o h), by simp [hwo], hrd, hrg,
      fun hw l => ?_⟩
    rw [hwo, hwr]; exact hw l
  obtain ⟨s1, hext, hall⟩ := IH
  refine ⟨hsub.trans (hdB.trans s1), fun q hq => ⟨e0.trans (hext q hq).1, (hext q hq).2⟩,
    fun V mf hV => ?_⟩
  obtain ⟨cov, pw, hwm, fol⟩ := hall V mf hV
  refine ⟨fun h => cov (fun x hx => h x (hcond ▸ hx)), pw,
    fun q hq l => ⟨fun hl => (hwm q hq l).1 (hwc.symm ▸ hl), fun hl => (hwm q hq l).2 (hrc.symm ▸ hl)⟩,
    fun q hq hpc hob hnf th Mm hth' hmem hw hcont => ?_⟩
  have hobq : ∀ o ∈ pl.obls, holds V o.1 := fun o h => hob o ((hext q hq).1.obls o h)
  obtain ⟨⟨xv, ptr, hxv, hp, hpriv, hstore⟩, hlt⟩ := step_follow hc hcap hstep hsteps
    (hdB.trans s1) hV (fun y hy => hobq y (hobl y hy)) hth'
  obtain ⟨o0, hoff, hoS, hin, hout, hinit_out⟩ := hsem V mf hV hobq
  simp only [SVOK, hoff] at hp
  subst hp
  obtain ⟨pm', hst', hpr'⟩ := priv_store_scalar c.L c.ftz hpriv hty hxv hlo hhi hlv hoS hin hout hinit_out
  obtain ⟨t', he, hok⟩ := hstore pm' (th1.priv.setBytes al bytes' init') hst' hpr'
  have hst := GroupLink.steps_of_next he
  have hn := GroupLink.next_step (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz) L.cap
    hth'.stage hth'.spin hth'.cap hlt he
  have hg2 : GThOK V pl.th { th with t := t', pm := pm' } :=
    ⟨hth ▸ hok, hth'.stage, hth'.spin, hth'.cap, by rw [hth]; exact lane_of_next hth' he (step_lane hstep)⟩
  have hw2 : WInv pl := by unfold WInv; rw [hwo, hwr]; exact hw
  obtain ⟨hgo', hres⟩ := fol q hq hpc hob hnf { th with t := t', pm := pm' } Mm hg2 (hview ▸ hmem) hw2 hcont
  refine ⟨fun f hf => ?_, ?_⟩
  · cases f with
    | zero => omega
    | succ f' =>
      dsimp only [yprog] at hgo' ⊢
      rw [GroupLink.go_step (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz) L.cap
        hth'.stage hth'.spin hth'.cap hlt he f', hgo' (f' + 1) (by omega)]
      unfold nxOf; rw [← hn]
  · unfold nxOf at hres ⊢
    rw [hn]; exact hres

/-- Private load of a composite type (`decodeBytes` simulates `Concrete.ops.load`). -/
theorem priv_load_comp (L : Layout) (ftz : Bool) {ty : Ty} {n : Nat}
    (hcsz : codecSize L ty = some n) {bs : Array Arg} (hbsz : bs.size = n)
    {d d' : Dag} {sv : SV} (hdec : (decodeBytes L ty bs).run d = .ok (sv, d')) :
    0 < n ∧ d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf →
      ∀ {sp : SPriv} {pm : Concrete.Priv} (hp : PrivOK V sp pm) {al o : Nat}
        (hlo : sp.base ≤ al) (hhi : al < sp.base + sp.allocs.size)
        (hlv : (sp.allocs[al - sp.base]'(by omega)).live = true)
        (hb : o + n ≤ (sp.allocs[al - sp.base]'(by omega)).size)
        (hinit : ∀ i < n, o + i ∈ (sp.allocs[al - sp.base]'(by omega)).init),
        (∀ i < n, (((sp.allocs[al - sp.base]'(by omega)).bytes.getD (o + i) (.imm 0)).val V 8).toNat =
          (bs[i]!.val V 8).toNat) →
        ∃ v, (Concrete.ops L ftz).load pm ty (.ptr 0 ⟨al, (o : Int)⟩) none = .ok v ∧ SVOK V sv v := by
  obtain ⟨hn0, ⟨ti, hti, hts⟩, -⟩ := codecSize_ok L ftz hcsz
  obtain ⟨sdec, vdec⟩ := decodeBytes_ok_mem_at L hdec
  refine ⟨hn0, sdec, fun V m0 mf hc sp pm hp al o hlo hhi hlv hb hinit hbytes => ?_⟩
  have hk1 : al - sp.base < sp.allocs.size := by omega
  have hk2 : al - sp.base < pm.mem.allocs.size := by rw [hp.2.2.1]; exact hk1
  have ha := hp.2.2.2 (al - sp.base) hk1 hk2
  have hloc := priv_loc_ok hp (off := (o : Int)) hlo hhi
  have hacc := mem_access_priv hp (n := n) (w := false) hlo hhi hlv hb
  obtain ⟨v, hdv, hsv⟩ := vdec V m0 mf hc o
    pm.mem.allocs[al - sp.base]!.data pm.mem.allocs[al - sp.base]!.state
    (fun i hi => by
      have hi' : i < n := by omega
      rw [getElem!_pos pm.mem.allocs (al - sp.base) hk2, (ha.2.2.2.2 (o + i) (by omega) (hinit i hi')).1]
      exact hbytes i hi')
    (fun i hi => by
      have hi' : i < n := by omega
      rw [getElem!_pos pm.mem.allocs (al - sp.base) hk2, (ha.2.2.2.2 (o + i) (by omega) (hinit i hi')).2]
      exact stInit_clean)
  refine ⟨v, ?_, hsv⟩
  simp only [Concrete.ops, hloc, Mem.load, hti, hts, hacc, hdv, bind, Except.bind, pure, Except.pure, Except.mapError]

/-- Private store of a dense composite type (`encodeBytes` simulates `Concrete.ops.store`). -/
theorem priv_store_comp (L : Layout) (ftz : Bool) {V : Nat → PBV} {sp : SPriv} {pm : Concrete.Priv}
    (hp : PrivOK V sp pm) {ty : Ty} {v : SV} {xv : Val} {al o n : Nat} {bs : Array Arg}
    {d d' : Dag} (hcsz : codecSize L ty = some n) (hdense : isDense L ty = true)
    (henc : (encodeBytes L ty v n).run d = .ok (bs, d'))
    {m0 mf : Loc → UInt8} (hc : d'.Cons V m0 mf) (hxv : SVOK V v xv)
    (hlo : sp.base ≤ al) (hhi : al < sp.base + sp.allocs.size)
    (hlv : (sp.allocs[al - sp.base]'(by omega)).live = true)
    (hb : o + n ≤ (sp.allocs[al - sp.base]'(by omega)).size)
    {bytes' : Std.HashMap Nat Arg} {init' : Std.HashSet Nat}
    (hin : ∀ i < n, ((bytes'.getD (o + i) (.imm 0)).val V 8).toNat = (bs[i]!.val V 8).toNat)
    (hout : ∀ j < (sp.allocs[al - sp.base]'(by omega)).size, (j < o ∨ o + n ≤ j) →
      ((bytes'.getD j (.imm 0)).val V 8).toNat = (((sp.allocs[al - sp.base]'(by omega)).bytes.getD j (.imm 0)).val V 8).toNat)
    (hinit_out : ∀ j < (sp.allocs[al - sp.base]'(by omega)).size, (j < o ∨ o + n ≤ j) →
      j ∈ init' → j ∈ (sp.allocs[al - sp.base]'(by omega)).init) :
    ∃ pm', (Concrete.ops L ftz).store pm ty xv (.ptr 0 ⟨al, (o : Int)⟩) none = .ok pm' ∧
      PrivOK V (sp.setBytes al bytes' init') pm' := by
  obtain ⟨hn0, ⟨ti, hti, hts⟩, -⟩ := codecSize_ok L ftz hcsz
  obtain ⟨hbsz, -, venc⟩ := encodeBytes_ok_mem L henc
  obtain ⟨dB, sB, hencC, hdSz, hsSz, hbytes, -, hinitS⟩ := venc V m0 mf hc xv hxv
  have hk1 : al - sp.base < sp.allocs.size := by omega
  have hk2 : al - sp.base < pm.mem.allocs.size := by rw [hp.2.2.1]; exact hk1
  have ha := hp.2.2.2 (al - sp.base) hk1 hk2
  have hloc := priv_loc_ok hp (off := (o : Int)) hlo hhi
  have hacc := mem_access_priv hp (n := n) (w := true) hlo hhi hlv hb
  have hsz_d : (copyIn pm.mem.allocs[al - sp.base]!.data o dB 0 n).size =
      (sp.allocs[al - sp.base]'(by omega)).size := by
    rw [size_copyIn, getElem!_pos pm.mem.allocs (al - sp.base) hk2]; exact ha.2.2.1
  have hsz_s : (copyIn pm.mem.allocs[al - sp.base]!.state o sB 0 n).size =
      (copyIn pm.mem.allocs[al - sp.base]!.data o dB 0 n).size := by
    rw [size_copyIn, size_copyIn]; exact pm.mem.allocs[al - sp.base]!.wf
  let a' : Sem.Alloc :=
    ⟨pm.mem.allocs[al - sp.base]!.kind, pm.mem.allocs[al - sp.base]!.as,
     copyIn pm.mem.allocs[al - sp.base]!.data o dB 0 n,
     copyIn pm.mem.allocs[al - sp.base]!.state o sB 0 n,
     pm.mem.allocs[al - sp.base]!.live, pm.mem.allocs[al - sp.base]!.name, hsz_s⟩
  have hst_eq : Mem.store L pm.mem ty xv ⟨al - sp.base + firstId, (o : Int)⟩ =
      .ok { allocs := pm.mem.allocs.set! (al - sp.base) a' } := by
    unfold Mem.store
    simp only [hti, hts, hacc, hencC, bind, Except.bind, pure, Except.pure]
    congr 1; congr 1
    apply Array.ext
    · simp [Array.set!_eq_setIfInBounds]
    · intro i h1 h2
      simp [Array.set!_eq_setIfInBounds, a']
  refine ⟨{ pm with mem := { allocs := pm.mem.allocs.set! (al - sp.base) a' } }, ?_, ?_⟩
  · simp only [Concrete.ops, hloc, hst_eq, bind, Except.bind, pure, Except.pure, Except.mapError]
  · refine priv_update_alloc_ok hp hlo hhi hsz_d hsz_s fun j hj hmem => ?_
    have hj_d : j < pm.mem.allocs[al - sp.base]!.data.size := by
      rw [getElem!_pos pm.mem.allocs (al - sp.base) hk2, ha.2.2.1]; exact hj
    have hj_s : j < pm.mem.allocs[al - sp.base]!.state.size := by
      rw [pm.mem.allocs[al - sp.base]!.wf]; exact hj_d
    refine ⟨?_, ?_⟩
    · rw [get!_copyIn]; split
      · rename_i hcond
        have hji : j - o < n := by omega
        have h1 := hbytes (j - o) hji
        have h2 := hin (j - o) hji
        rw [show o + (j - o) = j by omega] at h2
        simpa [Nat.zero_add, h2] using h1
      · rename_i hcond
        have hout' : j < o ∨ o + n ≤ j := by omega
        have hmem0 := hinit_out j hj hout' hmem
        rw [getElem!_pos pm.mem.allocs (al - sp.base) hk2,
            (ha.2.2.2.2 j hj hmem0).1, ← hout j hj hout']
    · rw [get!_copyIn]; split
      · rename_i hcond
        have hji : j - o < n := by omega
        have hst := hinitS ti hdense hti hts (j - o) hji
        simpa [Nat.zero_add] using hst
      · rename_i hcond
        have hout' : j < o ∨ o + n ≤ j := by omega
        have hmem0 := hinit_out j hj hout' hmem
        rw [getElem!_pos pm.mem.allocs (al - sp.base) hk2]; exact (ha.2.2.2.2 j hj hmem0).2

/-- `explore` after a composite private load (constant or symbolic offset). -/
theorem ex_pload_comp (hc : ProgOK c p) (hcap : 0 < L.cap)
    {pa pl : Path} {d d' dA dB d1 : Dag} {ps : Array (Path × PEnd)} {ty : Ty} {al : Nat}
    {offA : Arg} {dst : Nat} {th1 : STh} {obls' : Array (Arg × String)} {n : Nat}
    {bs : Array Arg} {sv : SV}
    (hstep : (step c pa.th).run { dag := d, obls := pa.obls } =
      .ok (.pload ty (.ptr 0 al offA) dst th1, { dag := d', obls := obls' }))
    (hsteps : ¬ 2 * pa.th.steps > L.cap)
    (hcsz : codecSize c.L ty = some n) (hbsz : bs.size = n)
    (hlo : th1.priv.base ≤ al) (hhi : al < th1.priv.base + th1.priv.allocs.size)
    (hlv : (th1.priv.allocs[al - th1.priv.base]'(by omega)).live = true)
    (hdA : d'.Sub dA) (hdec : (decodeBytes c.L ty bs).run dA = .ok (sv, dB))
    (hth : pl.th = { th1 with regs := th1.regs.setIfInBounds dst sv })
    (hcond : pl.conds = pa.conds) (hobl : ∀ o ∈ obls', o ∈ pl.obls)
    (hwr : pl.writes = pa.writes) (hwo : pl.worder = pa.worder) (hwc : pl.wcond = pa.wcond)
    (hrc : pl.rcond = pa.rcond)
    (hrd : ∀ l ∈ pa.reads, l ∈ pl.reads) (hrg : ∀ r ∈ pa.regions, r ∈ pl.regions)
    (hsem : ∀ V mf, d1.Cons V m0 mf → (∀ o ∈ pl.obls, holds V o.1) →
      ∃ o0 : Nat, (offA.val V 64).toInt = o0 ∧
        o0 + n ≤ (th1.priv.allocs[al - th1.priv.base]'(by omega)).size ∧
        (∀ i < n, o0 + i ∈ (th1.priv.allocs[al - th1.priv.base]'(by omega)).init) ∧
        ∀ i < n, (((th1.priv.allocs[al - th1.priv.base]'(by omega)).bytes.getD (o0 + i) (.imm 0)).val V 8).toNat =
          (bs[i]!.val V 8).toNat)
    (IH : ExOK M c p L shared tg m0 stop pl dB d1 ps) :
    ExOK M c p L shared tg m0 stop pa d d1 ps := by
  obtain ⟨hsub, hobl0⟩ := step_ext hstep
  obtain ⟨hn0, sdec, vdec⟩ := priv_load_comp c.L c.ftz hcsz hbsz hdec
  have hview : PView pl shared = PView pa shared := by funext l; simp [PView, hwr]
  have e0 : Ext pa pl := by
    refine ⟨⟨#[], by simp [hcond]⟩, fun o h => hobl o (hobl0 o h), by simp [hwo], hrd, hrg,
      fun hw l => ?_⟩
    rw [hwo, hwr]; exact hw l
  obtain ⟨s1, hext, hall⟩ := IH
  refine ⟨hsub.trans (hdA.trans (sdec.trans s1)), fun q hq => ⟨e0.trans (hext q hq).1, (hext q hq).2⟩,
    fun V mf hV => ?_⟩
  obtain ⟨cov, pw, hwm, fol⟩ := hall V mf hV
  refine ⟨fun h => cov (fun x hx => h x (hcond ▸ hx)), pw,
    fun q hq l => ⟨fun hl => (hwm q hq l).1 (hwc.symm ▸ hl), fun hl => (hwm q hq l).2 (hrc.symm ▸ hl)⟩,
    fun q hq hpc hob hnf th Mm hth' hmem hw hcont => ?_⟩
  have hobq : ∀ o ∈ pl.obls, holds V o.1 := fun o h => hob o ((hext q hq).1.obls o h)
  obtain ⟨⟨ptr, hp, hpriv, hload⟩, hlt⟩ := step_follow hc hcap hstep hsteps
    (hdA.trans (sdec.trans s1)) hV (fun y hy => hobq y (hobl y hy)) hth'
  obtain ⟨o0, hoff, hoS, hinit0, hval⟩ := hsem V mf hV hobq
  simp only [SVOK, hoff] at hp
  subst hp
  obtain ⟨v, hld, hsv⟩ := vdec V m0 mf (hV.mono s1) hpriv hlo hhi hlv hoS hinit0 hval
  obtain ⟨t', he, hok⟩ := hload v sv hld hsv
  have hst := GroupLink.steps_of_next he
  have hn := GroupLink.next_step (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz) L.cap
    hth'.stage hth'.spin hth'.cap hlt he
  have hg2 : GThOK V pl.th { th with t := t', pm := th.pm } :=
    ⟨hth ▸ hok, hth'.stage, hth'.spin, hth'.cap, by rw [hth]; exact lane_of_next hth' he (step_lane hstep)⟩
  have hw2 : WInv pl := by unfold WInv; rw [hwo, hwr]; exact hw
  obtain ⟨hgo', hres⟩ := fol q hq hpc hob hnf { th with t := t', pm := th.pm } Mm hg2 (hview ▸ hmem) hw2 hcont
  refine ⟨fun f hf => ?_, ?_⟩
  · cases f with
    | zero => omega
    | succ f' =>
      dsimp only [yprog] at hgo' ⊢
      rw [GroupLink.go_step (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz) L.cap
        hth'.stage hth'.spin hth'.cap hlt he f', hgo' (f' + 1) (by omega)]
      unfold nxOf; rw [← hn]
  · unfold nxOf at hres ⊢
    rw [hn]; exact hres

/-- `explore` after a dense composite private store (constant or symbolic offset). -/
theorem ex_pstore_comp (hc : ProgOK c p) (hcap : 0 < L.cap)
    {pa pl : Path} {d d' dE dB d1 : Dag} {ps : Array (Path × PEnd)} {ty : Ty} {v : SV} {al : Nat}
    {offA : Arg} {th1 : STh} {obls' : Array (Arg × String)} {n : Nat} {bs : Array Arg}
    {bytes' : Std.HashMap Nat Arg} {init' : Std.HashSet Nat}
    (hstep : (step c pa.th).run { dag := d, obls := pa.obls } =
      .ok (.pstore ty v (.ptr 0 al offA) th1, { dag := d', obls := obls' }))
    (hsteps : ¬ 2 * pa.th.steps > L.cap)
    (hcsz : codecSize c.L ty = some n) (hdense : isDense c.L ty = true)
    (hlo : th1.priv.base ≤ al) (hhi : al < th1.priv.base + th1.priv.allocs.size)
    (hlv : (th1.priv.allocs[al - th1.priv.base]'(by omega)).live = true)
    (henc : (encodeBytes c.L ty v n).run d' = .ok (bs, dE))
    (hdB : dE.Sub dB)
    (hth : pl.th = { th1 with priv := th1.priv.setBytes al bytes' init' })
    (hcond : pl.conds = pa.conds) (hobl : ∀ o ∈ obls', o ∈ pl.obls)
    (hwr : pl.writes = pa.writes) (hwo : pl.worder = pa.worder) (hwc : pl.wcond = pa.wcond)
    (hrc : pl.rcond = pa.rcond)
    (hrd : ∀ l ∈ pa.reads, l ∈ pl.reads) (hrg : ∀ r ∈ pa.regions, r ∈ pl.regions)
    (hsem : ∀ V mf, d1.Cons V m0 mf → (∀ o ∈ pl.obls, holds V o.1) →
      ∃ o0 : Nat, (offA.val V 64).toInt = o0 ∧
        o0 + n ≤ (th1.priv.allocs[al - th1.priv.base]'(by omega)).size ∧
        (∀ i < n, ((bytes'.getD (o0 + i) (.imm 0)).val V 8).toNat = (bs[i]!.val V 8).toNat) ∧
        (∀ j < (th1.priv.allocs[al - th1.priv.base]'(by omega)).size, (j < o0 ∨ o0 + n ≤ j) →
          ((bytes'.getD j (.imm 0)).val V 8).toNat =
          (((th1.priv.allocs[al - th1.priv.base]'(by omega)).bytes.getD j (.imm 0)).val V 8).toNat) ∧
        (∀ j < (th1.priv.allocs[al - th1.priv.base]'(by omega)).size, (j < o0 ∨ o0 + n ≤ j) →
          j ∈ init' → j ∈ (th1.priv.allocs[al - th1.priv.base]'(by omega)).init))
    (IH : ExOK M c p L shared tg m0 stop pl dB d1 ps) :
    ExOK M c p L shared tg m0 stop pa d d1 ps := by
  obtain ⟨hsub, hobl0⟩ := step_ext hstep
  obtain ⟨-, senc, -⟩ := encodeBytes_ok_mem c.L henc
  have hview : PView pl shared = PView pa shared := by funext l; simp [PView, hwr]
  have e0 : Ext pa pl := by
    refine ⟨⟨#[], by simp [hcond]⟩, fun o h => hobl o (hobl0 o h), by simp [hwo], hrd, hrg,
      fun hw l => ?_⟩
    rw [hwo, hwr]; exact hw l
  obtain ⟨s1, hext, hall⟩ := IH
  refine ⟨hsub.trans (senc.trans (hdB.trans s1)), fun q hq => ⟨e0.trans (hext q hq).1, (hext q hq).2⟩,
    fun V mf hV => ?_⟩
  obtain ⟨cov, pw, hwm, fol⟩ := hall V mf hV
  refine ⟨fun h => cov (fun x hx => h x (hcond ▸ hx)), pw,
    fun q hq l => ⟨fun hl => (hwm q hq l).1 (hwc.symm ▸ hl), fun hl => (hwm q hq l).2 (hrc.symm ▸ hl)⟩,
    fun q hq hpc hob hnf th Mm hth' hmem hw hcont => ?_⟩
  have hobq : ∀ o ∈ pl.obls, holds V o.1 := fun o h => hob o ((hext q hq).1.obls o h)
  obtain ⟨⟨xv, ptr, hxv, hp, hpriv, hstore⟩, hlt⟩ := step_follow hc hcap hstep hsteps
    (senc.trans (hdB.trans s1)) hV (fun y hy => hobq y (hobl y hy)) hth'
  obtain ⟨o0, hoff, hoS, hin, hout, hinit_out⟩ := hsem V mf hV hobq
  simp only [SVOK, hoff] at hp
  subst hp
  obtain ⟨pm', hst', hpr'⟩ := priv_store_comp c.L c.ftz hpriv hcsz hdense henc
    (hV.mono (hdB.trans s1)) hxv hlo hhi hlv hoS hin hout hinit_out
  obtain ⟨t', he, hok⟩ := hstore pm' (th1.priv.setBytes al bytes' init') hst' hpr'
  have hst := GroupLink.steps_of_next he
  have hn := GroupLink.next_step (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz) L.cap
    hth'.stage hth'.spin hth'.cap hlt he
  have hg2 : GThOK V pl.th { th with t := t', pm := pm' } :=
    ⟨hth ▸ hok, hth'.stage, hth'.spin, hth'.cap, by rw [hth]; exact lane_of_next hth' he (step_lane hstep)⟩
  have hw2 : WInv pl := by unfold WInv; rw [hwo, hwr]; exact hw
  obtain ⟨hgo', hres⟩ := fol q hq hpc hob hnf { th with t := t', pm := pm' } Mm hg2 (hview ▸ hmem) hw2 hcont
  refine ⟨fun f hf => ?_, ?_⟩
  · cases f with
    | zero => omega
    | succ f' =>
      dsimp only [yprog] at hgo' ⊢
      rw [GroupLink.go_step (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz) L.cap
        hth'.stage hth'.spin hth'.cap hlt he f', hgo' (f' + 1) (by omega)]
      unfold nxOf; rw [← hn]
  · unfold nxOf at hres ⊢
    rw [hn]; exact hres

/-- `explore` after a private `llvm.memset`. -/
theorem ex_memset_priv (hc : ProgOK c p) (hcap : 0 < L.cap)
    {pa : Path} {d d' d1 : Dag} {ps : Array (Path × PEnd)} {v : Arg} {al o n : Nat}
    {th1 : STh} {obls' : Array (Arg × String)}
    (hstep : (step c pa.th).run { dag := d, obls := pa.obls } =
      .ok (.memset v (.ptr 0 al (.imm o)) n th1, { dag := d', obls := obls' }))
    (hsteps : ¬ 2 * pa.th.steps > L.cap)
    (ho : o < 2 ^ 63)
    (hlo : th1.priv.base ≤ al) (hhi : al < th1.priv.base + th1.priv.allocs.size)
    (hlv : (th1.priv.allocs[al - th1.priv.base]'(by omega)).live = true)
    (hb : o + n ≤ (th1.priv.allocs[al - th1.priv.base]'(by omega)).size)
    (IH : ExOK M c p L shared tg m0 stop
      ({ pa with obls := obls', th := { th1 with priv := (th1.priv.setBytes al
          ((List.range n).foldl (fun m i => m.insert (o + i) v)
            (th1.priv.allocs[al - th1.priv.base]'(by omega)).bytes)
          ((List.range n).foldl (fun s i => s.insert (o + i))
            (th1.priv.allocs[al - th1.priv.base]'(by omega)).init)) } } : Path) d' d1 ps) :
    ExOK M c p L shared tg m0 stop pa d d1 ps := by
  obtain ⟨hsub, hobl⟩ := step_ext hstep
  let a := th1.priv.allocs[al - th1.priv.base]'(by omega)
  let bytes' := (List.range n).foldl (fun m i => m.insert (o + i) v) a.bytes
  let init' := (List.range n).foldl (fun s i => s.insert (o + i)) a.init
  have e0 : Ext pa { pa with obls := obls', th := { th1 with priv := th1.priv.setBytes al bytes' init' } } :=
    ⟨⟨#[], by simp⟩, hobl, fun _ h => h, fun _ h => h, fun _ h => h, id⟩
  obtain ⟨s1, hext, hall⟩ := IH
  refine ⟨hsub.trans s1, fun q hq => ⟨e0.trans (hext q hq).1, (hext q hq).2⟩, fun V mf hV => ?_⟩
  obtain ⟨cov, pw, hwm, fol⟩ := hall V mf hV
  refine ⟨cov, pw, hwm, fun q hq hpc hob hnf th Mm hth hmem hw hcont => ?_⟩
  obtain ⟨⟨hn0, hn64, hpriv, hms⟩, hlt⟩ := step_follow hc hcap hstep hsteps s1 hV
    (fun y hy => hob y ((hext q hq).1.obls y hy)) hth
  have hbyte : (Int.u64 (v.val V 8)).toUInt8.toNat = (v.val V 8).toNat := by
    have hv8 : (v.val V 8).toNat < 256 := BitVec.isLt _
    simp only [Int.u64, UInt64.toUInt8, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : (v.val V 8).toNat < 2 ^ 64)]
    change (UInt8.ofNat (v.val V 8).toNat).toNat = (v.val V 8).toNat
    simp [UInt8.ofNat, Nat.mod_eq_of_lt hv8]
  obtain ⟨hin, hout⟩ := priv_foldl_insert a.bytes o (fun _ => v) n
  obtain ⟨m', hm', hpr'⟩ := priv_memset_ok hpriv (al := al) (o := o) (n := n) (v := v)
    (c := (Int.u64 (v.val V 8)).toUInt8) hbyte hlo hhi hlv hb
    (fun i hi => by rw [hin i hi]) (fun j _ hj => by rw [hout j hj])
    (fun j _ hj hmem => priv_foldl_init a.init o n j hmem hj)
  have hloc := priv_loc_ok hpriv (off := (o : Int)) hlo hhi
  rw [← imm_toInt ho] at hloc hm'
  obtain ⟨t', he, hok⟩ := hms { th.pm with mem := m' } (th1.priv.setBytes al bytes' init')
    ⟨_, hloc, m', hm', rfl⟩ hpr'
  have hst := GroupLink.steps_of_next he
  have hn := GroupLink.next_step (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz) L.cap
    hth.stage hth.spin hth.cap hlt he
  obtain ⟨hgo', hres⟩ := fol q hq hpc hob hnf { th with t := t', pm := { th.pm with mem := m' } } Mm
    ⟨hok, hth.stage, hth.spin, hth.cap, lane_of_next hth he (step_lane hstep)⟩ hmem hw hcont
  refine ⟨fun f hf => ?_, ?_⟩
  · cases f with
    | zero => omega
    | succ f' =>
      dsimp only [yprog] at hgo' ⊢
      rw [GroupLink.go_step (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz) L.cap
        hth.stage hth.spin hth.cap hlt he f', hgo' (f' + 1) (by omega)]
      unfold nxOf; rw [← hn]
  · unfold nxOf at hres ⊢; rw [hn]; exact hres

/-- `explore` after a shared `llvm.memset`. -/
theorem ex_memset_shared (hc : ProgOK c p) (hcap : 0 < L.cap)
    {pa : Path} {d d' d1 : Dag} {ps : Array (Path × PEnd)} {v : Arg} {as al o n S : Nat}
    {th1 : STh} {obls' : Array (Arg × String)}
    (hstep : (step c pa.th).run { dag := d, obls := pa.obls } =
      .ok (.memset v (.ptr as al (.imm o)) n th1, { dag := d', obls := obls' }))
    (hsteps : ¬ 2 * pa.th.steps > L.cap)
    (has : 0 < as) (has3 : as ≤ 3) (hSz : L.sizes.get? (as, al) = some S)
    (ho : o < 2 ^ 63) (hon : o + n ≤ S)
    (IH : ExOK M c p L shared tg m0 stop (pa.stored th1 obls' (Array.replicate n v) as al o n) d' d1 ps) :
    ExOK M c p L shared tg m0 stop pa d d1 ps := by
  obtain ⟨hsub, hobl⟩ := step_ext hstep
  let bs := Array.replicate n v
  obtain ⟨F1, F2, F3, F4, F5, F6, F7⟩ := storeFold_spec bs as al o pa.writes pa.worder pa.wcond n
  have e0 : Ext pa (pa.stored th1 obls' bs as al o n) :=
    ⟨⟨#[], by simp [Path.stored]⟩, hobl, F3, fun _ h => h, fun _ h => h, fun hw => (F5 hw).2⟩
  obtain ⟨s1, hext, hall⟩ := IH
  refine ⟨hsub.trans s1, fun q hq => ⟨e0.trans (hext q hq).1, (hext q hq).2⟩, fun V mf hV => ?_⟩
  obtain ⟨cov, pw, hwm, fol⟩ := hall V mf hV
  have hwc_step : ∀ l, holds V (pa.wcond.getD l (.imm 0)) →
      holds V ((pa.stored th1 obls' bs as al o n).wcond.getD l (.imm 0)) := by
    intro l hl
    by_cases ha : ∃ i < n, l = sloc as al o i
    · obtain ⟨i, hi, rfl⟩ := ha
      rw [show (pa.stored th1 obls' bs as al o n).wcond.getD (sloc as al o i) (.imm 0) = .imm 1 from
        getD_of_get? (F6 i hi)]
      exact holds_one V
    · have hne : ∀ i < n, l ≠ sloc as al o i := fun i hi e => ha ⟨i, hi, e⟩
      simp only [Path.stored, Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?,
        F7 l hne] at hl ⊢
      exact hl
  refine ⟨cov, pw, fun q hq l => ⟨fun hl => (hwm q hq l).1 (hwc_step l hl), (hwm q hq l).2⟩,
    fun q hq hpc hob hnf th Mm hth hmem hw hcont => ?_⟩
  obtain ⟨⟨hn0, hn64, hrest⟩, hlt⟩ := step_follow hc hcap hstep hsteps s1 hV
    (fun y hy => hob y ((hext q hq).1.obls y hy)) hth
  have hsh_ex : ∃ t' name rty vs line w,
      Eval.step (Concrete.ops c.L c.ftz) (yprog p) GroupEval.noHook th.t th.pm () =
        .stop (.call name rty vs line) t' th.pm () ∧
      name.startsWith "llvm.memset" = true ∧ notOtherCall name ∧
      vs[0]? = some (.ptr as ⟨al, ((Arg.imm o).val V 64).toInt⟩) ∧
      vs[1]? = some (.int 8 (Int.u64 (v.val V 8))) ∧
      vs[2]? = some (.int w (UInt64.ofNat n)) ∧
      ThOK V th1 t' th.pm := by
    cases as with
    | zero => omega
    | succ as' => exact hrest.2.2
  obtain ⟨t', name, rty, vs, line, w, he, hms_sw, hno, h0, h1, h2, hok⟩ := hsh_ex
  rw [imm_toInt ho] at h0
  let bsC : ByteArray := ⟨Array.replicate n (Int.u64 (v.val V 8)).toUInt8⟩
  have hns := GroupLink.next_memset (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz)
    L.cap hth.stage hth.spin hth.cap hlt he hms_sw hno h0 h1 h2 hn0 hn64 has has3 (by omega)
  have hbsC_sz : bsC.size = n := by simp [bsC, ByteArray.size]
  have hsr := GroupLink.store_run (nxOf M c p L.cap) (bs := bsC) (by omega)
    ⟨as, al, ((o : Int)).toNat⟩ line (GroupEval.resumed { th with t := t', pm := th.pm } none) Mm
  have hg2 : GThOK V th1 (GroupEval.resumed { th with t := t', pm := th.pm } none) :=
    gth_resumed_none hth hok (lane_of_stop hth he (step_lane hstep))
  have hw2 := (F5 hw).2
  have hbyte : ∀ i < n, (bsC.data[i]!).toNat = (bs[i]!.val V 8).toNat := fun i hi => by
    have h1' : bsC.data[i]! = (Int.u64 (v.val V 8)).toUInt8 := by
      rw [getElem!_pos _ i (by simp [bsC, hi])]; simp [bsC]
    have h2' : bs[i]! = v := by
      rw [getElem!_pos _ i (by simp [bs, hi])]; simp [bs]
    rw [h1', h2']
    have hv8 : (v.val V 8).toNat < 256 := BitVec.isLt _
    simp only [Int.u64, UInt64.toUInt8, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : (v.val V 8).toNat < 2 ^ 64)]
    change (UInt8.ofNat (v.val V 8).toNat).toNat = (v.val V 8).toNat
    simp [UInt8.ofNat, Nat.mod_eq_of_lt hv8]
  have hmem2 : MemOK V m0 tg (PView (pa.stored th1 obls' bs as al o n) shared)
      (writeN Mm ⟨as, al, ((o : Int)).toNat⟩ bsC bsC.size) := by
    intro a
    by_cases ha : ∃ i < n, a = sloc as al o i
    · obtain ⟨i, hi, rfl⟩ := ha
      have : PView (pa.stored th1 obls' bs as al o n) shared (sloc as al o i) = some bs[i]! := by
        simp only [PView, Path.stored]; rw [F1 i hi]; rfl
      rw [this]; simp only
      rw [← loc_add_sloc, GroupLink.writeN_at _ _ _ (by omega), hbyte i hi]
    · have hne : ∀ i < n, a ≠ sloc as al o i := fun i hi e => ha ⟨i, hi, e⟩
      have : PView (pa.stored th1 obls' bs as al o n) shared a = PView pa shared a := by
        simp only [PView, Path.stored]; rw [F2 a hne]
      rw [this, GroupLink.writeN_off _ _ _ fun i hi e => hne i (by omega) (e.trans (loc_add_sloc ..))]
      exact hmem a
  obtain ⟨_, k, x', M', W, R, hst, hW, hR, hB, hM, hun, hend⟩ := fol q hq hpc hob hnf _ _ hg2 hmem2 hw2 hcont
  have hwo : ∀ i < n, sloc as al o i ∈ q.1.worder := fun i hi =>
    (hext q hq).1.worder _ ((F5 hw).1 i hi)
  refine ⟨fun f hf => ?_, bsC.size + k, x', M',
    fun a => (∃ i < bsC.size, a = (⟨as, al, ((o : Int)).toNat⟩ : Loc).add i) ∨ W a,
    fun a => False ∨ R a, ?_, ?_, ?_, ?_, hM, ?_, hend⟩
  · cases f with
    | zero => omega
    | succ f' =>
      dsimp only [yprog]
      exact GroupLink.go_memset (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz)
        L.cap hth.stage hth.spin hth.cap hlt he hms_sw hno h0 h1 h2 hn0 hn64 has has3 (by omega) f'
  · unfold nxOf at hst ⊢; rw [hns]; exact GroupLink.Steps.trans _ hsr hst
  · rintro a (⟨i, hi, rfl⟩ | h)
    · rw [loc_add_sloc]
      refine ⟨hwo i (by omega), (hwm q hq _).1 ?_⟩
      rw [show (pa.stored th1 obls' bs as al o n).wcond.getD (sloc as al o i) (.imm 0) = .imm 1 from
        getD_of_get? (F6 i (by omega))]
      exact holds_one V
    · exact hW a h
  · rintro a (h | h)
    · exact h.elim
    · exact hR a h
  · rintro a ((⟨i, hi, rfl⟩ | h) | (h | h))
    · exact ⟨S, hSz, by simp [Loc.add]; omega⟩
    · exact hB a (.inl h)
    · exact h.elim
    · exact hB a (.inr h)
  · intro a ha
    rw [hun a ha, GroupLink.writeN_off]
    intro i hi e
    exact ha (e ▸ (loc_add_sloc .. ▸ hwo i (by omega)))

/-- `explore` after private-to-private `llvm.memcpy`/`memmove`. -/
theorem ex_memcpy_pp (hc : ProgOK c p) (hcap : 0 < L.cap)
    {pa : Path} {d d' d1 : Dag} {ps : Array (Path × PEnd)} {alD oD alS oS n : Nat}
    {th1 : STh} {obls' : Array (Arg × String)}
    (hstep : (step c pa.th).run { dag := d, obls := pa.obls } =
      .ok (.memcpy (.ptr 0 alD (.imm oD)) (.ptr 0 alS (.imm oS)) n th1, { dag := d', obls := obls' }))
    (hsteps : ¬ 2 * pa.th.steps > L.cap)
    (hoD : oD < 2 ^ 63) (hoS : oS < 2 ^ 63)
    (hloS : th1.priv.base ≤ alS) (hhiS : alS < th1.priv.base + th1.priv.allocs.size)
    (hlvS : (th1.priv.allocs[alS - th1.priv.base]'(by omega)).live = true)
    (hbS : oS + n ≤ (th1.priv.allocs[alS - th1.priv.base]'(by omega)).size)
    (hinitS : ∀ i < n, oS + i ∈ (th1.priv.allocs[alS - th1.priv.base]'(by omega)).init)
    (hloD : th1.priv.base ≤ alD) (hhiD : alD < th1.priv.base + th1.priv.allocs.size)
    (hlvD : (th1.priv.allocs[alD - th1.priv.base]'(by omega)).live = true)
    (hbD : oD + n ≤ (th1.priv.allocs[alD - th1.priv.base]'(by omega)).size)
    (IH : ExOK M c p L shared tg m0 stop
      ({ pa with obls := obls', th := { th1 with priv := (th1.priv.setBytes alD
          ((List.range n).foldl (fun m i => m.insert (oD + i)
            (((Array.range n).map fun j => (th1.priv.allocs[alS - th1.priv.base]'(by omega)).bytes.getD (oS + j) (.imm 0))[i]!))
            (th1.priv.allocs[alD - th1.priv.base]'(by omega)).bytes)
          ((List.range n).foldl (fun s i => s.insert (oD + i))
            (th1.priv.allocs[alD - th1.priv.base]'(by omega)).init)) } } : Path) d' d1 ps) :
    ExOK M c p L shared tg m0 stop pa d d1 ps := by
  obtain ⟨hsub, hobl⟩ := step_ext hstep
  let aS := th1.priv.allocs[alS - th1.priv.base]'(by omega)
  let aD := th1.priv.allocs[alD - th1.priv.base]'(by omega)
  let bs := (Array.range n).map fun j => aS.bytes.getD (oS + j) (.imm 0)
  let bytes' := (List.range n).foldl (fun m i => m.insert (oD + i) bs[i]!) aD.bytes
  let init' := (List.range n).foldl (fun s i => s.insert (oD + i)) aD.init
  have e0 : Ext pa { pa with obls := obls', th := { th1 with priv := th1.priv.setBytes alD bytes' init' } } :=
    ⟨⟨#[], by simp⟩, hobl, fun _ h => h, fun _ h => h, fun _ h => h, id⟩
  obtain ⟨s1, hext, hall⟩ := IH
  refine ⟨hsub.trans s1, fun q hq => ⟨e0.trans (hext q hq).1, (hext q hq).2⟩, fun V mf hV => ?_⟩
  obtain ⟨cov, pw, hwm, fol⟩ := hall V mf hV
  refine ⟨cov, pw, hwm, fun q hq hpc hob hnf th Mm hth hmem hw hcont => ?_⟩
  obtain ⟨⟨hn0, hn64, hpriv, hmc⟩, hlt⟩ := step_follow hc hcap hstep hsteps s1 hV
    (fun y hy => hob y ((hext q hq).1.obls y hy)) hth
  obtain ⟨hin, hout⟩ := priv_foldl_insert aD.bytes oD (fun i => bs[i]!) n
  have hin' : ∀ i < n, ((bytes'.getD (oD + i) (.imm 0)).val V 8).toNat =
      ((aS.bytes.getD (oS + i) (.imm 0)).val V 8).toNat := fun i hi => by
    rw [hin i hi, getElem!_pos bs i (by simp [bs, hi])]; simp [bs]
  obtain ⟨m', hm', hpr'⟩ := priv_memcpy_ok hpriv hloD hhiD hlvD hbD hloS hhiS hlvS hbS hinitS
    hin' (fun j _ hj => by rw [hout j hj])
    (fun j _ hj hmem => priv_foldl_init aD.init oD n j hmem hj)
  have hlocD := priv_loc_ok hpriv (off := (oD : Int)) hloD hhiD
  have hlocS := priv_loc_ok hpriv (off := (oS : Int)) hloS hhiS
  rw [← imm_toInt hoD] at hlocD hm'
  rw [← imm_toInt hoS] at hlocS hm'
  obtain ⟨t', he, hok⟩ := hmc { th.pm with mem := m' } (th1.priv.setBytes alD bytes' init')
    ⟨_, _, hlocD, hlocS, m', hm', rfl⟩ hpr'
  have hst := GroupLink.steps_of_next he
  have hn := GroupLink.next_step (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz) L.cap
    hth.stage hth.spin hth.cap hlt he
  obtain ⟨hgo', hres⟩ := fol q hq hpc hob hnf { th with t := t', pm := { th.pm with mem := m' } } Mm
    ⟨hok, hth.stage, hth.spin, hth.cap, lane_of_next hth he (step_lane hstep)⟩ hmem hw hcont
  refine ⟨fun f hf => ?_, ?_⟩
  · cases f with
    | zero => omega
    | succ f' =>
      dsimp only [yprog] at hgo' ⊢
      rw [GroupLink.go_step (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz) L.cap
        hth.stage hth.spin hth.cap hlt he f', hgo' (f' + 1) (by omega)]
      unfold nxOf; rw [← hn]
  · unfold nxOf at hres ⊢; rw [hn]; exact hres

/-- `explore` after private-to-shared `llvm.memcpy`/`memmove`. -/
theorem ex_memcpy_ps (hc : ProgOK c p) (hcap : 0 < L.cap)
    {pa : Path} {d d' d1 : Dag} {ps : Array (Path × PEnd)} {asD alD oD alS oS n SD : Nat}
    {th1 : STh} {obls' : Array (Arg × String)}
    (hstep : (step c pa.th).run { dag := d, obls := pa.obls } =
      .ok (.memcpy (.ptr asD alD (.imm oD)) (.ptr 0 alS (.imm oS)) n th1, { dag := d', obls := obls' }))
    (hsteps : ¬ 2 * pa.th.steps > L.cap)
    (hasD : 0 < asD) (hasD3 : asD ≤ 3) (hSD : L.sizes.get? (asD, alD) = some SD)
    (hoD : oD < 2 ^ 63) (hoS : oS < 2 ^ 63) (hoDS : oD + n ≤ SD)
    (hloS : th1.priv.base ≤ alS) (hhiS : alS < th1.priv.base + th1.priv.allocs.size)
    (hlvS : (th1.priv.allocs[alS - th1.priv.base]'(by omega)).live = true)
    (hbS : oS + n ≤ (th1.priv.allocs[alS - th1.priv.base]'(by omega)).size)
    (hinitS : ∀ i < n, oS + i ∈ (th1.priv.allocs[alS - th1.priv.base]'(by omega)).init)
    (IH : ExOK M c p L shared tg m0 stop
      (pa.stored th1 obls' ((Array.range n).map fun i =>
        (th1.priv.allocs[alS - th1.priv.base]'(by omega)).bytes.getD (oS + i) (.imm 0))
        asD alD oD n) d' d1 ps) :
    ExOK M c p L shared tg m0 stop pa d d1 ps := by
  obtain ⟨hsub, hobl⟩ := step_ext hstep
  let aS := th1.priv.allocs[alS - th1.priv.base]'(by omega)
  let bs := (Array.range n).map fun i => aS.bytes.getD (oS + i) (.imm 0)
  obtain ⟨F1, F2, F3, F4, F5, F6, F7⟩ := storeFold_spec bs asD alD oD pa.writes pa.worder pa.wcond n
  have e0 : Ext pa (pa.stored th1 obls' bs asD alD oD n) :=
    ⟨⟨#[], by simp [Path.stored]⟩, hobl, F3, fun _ h => h, fun _ h => h, fun hw => (F5 hw).2⟩
  obtain ⟨s1, hext, hall⟩ := IH
  refine ⟨hsub.trans s1, fun q hq => ⟨e0.trans (hext q hq).1, (hext q hq).2⟩, fun V mf hV => ?_⟩
  obtain ⟨cov, pw, hwm, fol⟩ := hall V mf hV
  have hwc_step : ∀ l, holds V (pa.wcond.getD l (.imm 0)) →
      holds V ((pa.stored th1 obls' bs asD alD oD n).wcond.getD l (.imm 0)) := by
    intro l hl
    by_cases ha : ∃ i < n, l = sloc asD alD oD i
    · obtain ⟨i, hi, rfl⟩ := ha
      rw [show (pa.stored th1 obls' bs asD alD oD n).wcond.getD (sloc asD alD oD i) (.imm 0) = .imm 1 from
        getD_of_get? (F6 i hi)]
      exact holds_one V
    · have hne : ∀ i < n, l ≠ sloc asD alD oD i := fun i hi e => ha ⟨i, hi, e⟩
      simp only [Path.stored, Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?,
        F7 l hne] at hl ⊢
      exact hl
  refine ⟨cov, pw, fun q hq l => ⟨fun hl => (hwm q hq l).1 (hwc_step l hl), (hwm q hq l).2⟩,
    fun q hq hpc hob hnf th Mm hth hmem hw hcont => ?_⟩
  obtain ⟨⟨hn0, hn64, hrest⟩, hlt⟩ := step_follow hc hcap hstep hsteps s1 hV
    (fun y hy => hob y ((hext q hq).1.obls y hy)) hth
  have hsh_ex : (c.L.info (.int 8)).toOption.map (·.alloc) = some 1 ∧
      ∃ t' name rty vs line w,
        Eval.step (Concrete.ops c.L c.ftz) (yprog p) GroupEval.noHook th.t th.pm () =
          .stop (.call name rty vs line) t' th.pm () ∧
        (name.startsWith "llvm.memcpy" = true ∨ name.startsWith "llvm.memmove" = true) ∧
        name.startsWith "llvm.memset" = false ∧ notOtherCall name ∧
        vs[0]? = some (.ptr asD ⟨alD, ((Arg.imm oD).val V 64).toInt⟩) ∧
        vs[1]? = some (.ptr 0 ⟨alS, ((Arg.imm oS).val V 64).toInt⟩) ∧
        vs[2]? = some (.int w (UInt64.ofNat n)) ∧
        ThOK V th1 t' th.pm := by
    cases asD with
    | zero => omega
    | succ asD' => exact ⟨hrest.2.2.2.1 (by simp), hrest.2.2.2.2⟩
  obtain ⟨hi8, t', name, rty, vs, line, w, he, hmc_sw, hnms, hno, h0, h1, h2, hok⟩ := hsh_ex
  rw [imm_toInt hoD] at h0
  rw [imm_toInt hoS] at h1
  obtain ⟨vC, bsC, hld, henc, hbsC_sz, hbyteC⟩ := priv_loadBytes_ok hok.priv c.L hi8 c.ftz hloS hhiS hlvS hbS hinitS
  have hns := GroupLink.next_memcpy_ps (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz)
    L.cap hth.stage hth.spin hth.cap hlt he hmc_sw hnms hno (fun _ => rfl) (fun _ => rfl)
    h0 h1 h2 hn0 hn64 hasD hasD3 (by omega) hld henc hbsC_sz
  have hsr := GroupLink.store_run (nxOf M c p L.cap) (bs := bsC) (by omega)
    ⟨asD, alD, ((oD : Int)).toNat⟩ line (GroupEval.resumed { th with t := t', pm := th.pm } none) Mm
  have hg2 : GThOK V th1 (GroupEval.resumed { th with t := t', pm := th.pm } none) :=
    gth_resumed_none hth hok (lane_of_stop hth he (step_lane hstep))
  have hw2 := (F5 hw).2
  have hmem2 : MemOK V m0 tg (PView (pa.stored th1 obls' bs asD alD oD n) shared)
      (writeN Mm ⟨asD, alD, ((oD : Int)).toNat⟩ bsC bsC.size) := by
    intro a
    by_cases ha : ∃ i < n, a = sloc asD alD oD i
    · obtain ⟨i, hi, rfl⟩ := ha
      have : PView (pa.stored th1 obls' bs asD alD oD n) shared (sloc asD alD oD i) = some bs[i]! := by
        simp only [PView, Path.stored]; rw [F1 i hi]; rfl
      rw [this]; simp only
      rw [← loc_add_sloc, GroupLink.writeN_at _ _ _ (by omega), hbyteC i hi,
          getElem!_pos bs i (by simp [bs, hi])]
      simp [bs, aS]
    · have hne : ∀ i < n, a ≠ sloc asD alD oD i := fun i hi e => ha ⟨i, hi, e⟩
      have : PView (pa.stored th1 obls' bs asD alD oD n) shared a = PView pa shared a := by
        simp only [PView, Path.stored]; rw [F2 a hne]
      rw [this, GroupLink.writeN_off _ _ _ fun i hi e => hne i (by omega) (e.trans (loc_add_sloc ..))]
      exact hmem a
  obtain ⟨_, k, x', M', W, R, hst, hW, hR, hB, hM, hun, hend⟩ := fol q hq hpc hob hnf _ _ hg2 hmem2 hw2 hcont
  have hwo : ∀ i < n, sloc asD alD oD i ∈ q.1.worder := fun i hi =>
    (hext q hq).1.worder _ ((F5 hw).1 i hi)
  refine ⟨fun f hf => ?_, bsC.size + k, x', M',
    fun a => (∃ i < bsC.size, a = (⟨asD, alD, ((oD : Int)).toNat⟩ : Loc).add i) ∨ W a,
    fun a => False ∨ R a, ?_, ?_, ?_, ?_, hM, ?_, hend⟩
  · cases f with
    | zero => omega
    | succ f' =>
      dsimp only [yprog]
      exact GroupLink.go_memcpy_ps (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz)
        L.cap hth.stage hth.spin hth.cap hlt he hmc_sw hnms hno (fun _ => rfl) (fun _ => rfl)
        h0 h1 h2 hn0 hn64 hasD hasD3 (by omega) hld henc hbsC_sz f'
  · unfold nxOf at hst ⊢; rw [hns]; exact GroupLink.Steps.trans _ hsr hst
  · rintro a (⟨i, hi, rfl⟩ | h)
    · rw [loc_add_sloc]
      refine ⟨hwo i (by omega), (hwm q hq _).1 ?_⟩
      rw [show (pa.stored th1 obls' bs asD alD oD n).wcond.getD (sloc asD alD oD i) (.imm 0) = .imm 1 from
        getD_of_get? (F6 i (by omega))]
      exact holds_one V
    · exact hW a h
  · rintro a (h | h)
    · exact h.elim
    · exact hR a h
  · rintro a ((⟨i, hi, rfl⟩ | h) | (h | h))
    · exact ⟨SD, hSD, by simp [Loc.add]; omega⟩
    · exact hB a (.inl h)
    · exact h.elim
    · exact hB a (.inr h)
  · intro a ha
    rw [hun a ha, GroupLink.writeN_off]
    intro i hi e
    exact ha (e ▸ (loc_add_sloc .. ▸ hwo i (by omega)))

/-- `explore` after shared-to-private `llvm.memcpy`/`memmove`. -/
theorem ex_memcpy_sp (hc : ProgOK c p) (hcap : 0 < L.cap) (hinit : InitOK init tg m0)
    {pa : Path} {d d' d2 d1 : Dag} {ps : Array (Path × PEnd)} {alD oD asS alS oS n SS : Nat}
    {th1 : STh} {obls' : Array (Arg × String)} {bl : List Arg}
    (hstep : (step c pa.th).run { dag := d, obls := pa.obls } =
      .ok (.memcpy (.ptr 0 alD (.imm oD)) (.ptr asS alS (.imm oS)) n th1, { dag := d', obls := obls' }))
    (hsteps : ¬ 2 * pa.th.steps > L.cap)
    (hasS : 0 < asS) (hasS3 : asS ≤ 3) (hSS : L.sizes.get? (asS, alS) = some SS)
    (hoD : oD < 2 ^ 63) (hoS : oS < 2 ^ 63) (hoSS : oS + n ≤ SS)
    (hloD : th1.priv.base ≤ alD) (hhiD : alD < th1.priv.base + th1.priv.allocs.size)
    (hlvD : (th1.priv.allocs[alD - th1.priv.base]'(by omega)).live = true)
    (hbD : oD + n ≤ (th1.priv.allocs[alD - th1.priv.base]'(by omega)).size)
    (hbl : (((Array.range n).map fun i => ({ space := asS, alloc := alS, off := oS + i } : Loc)).toList.mapM
      ({ pa with obls := obls' }.byte shared init)).run d' = .ok (bl, d2))
    (IH : ExOK M c p L shared tg m0 stop
      (let (r, rc) := addConstReads ((Array.range n).map fun i => ({ space := asS, alloc := alS, off := oS + i } : Loc)) pa.reads pa.rcond
       ({ pa with obls := obls', reads := r, rcond := rc, th := { th1 with priv := (th1.priv.setBytes alD ((List.range n).foldl (fun m i => m.insert (oD + i) bl.toArray[i]!) (th1.priv.allocs[alD - th1.priv.base]'(by omega)).bytes) ((List.range n).foldl (fun s i => s.insert (oD + i)) (th1.priv.allocs[alD - th1.priv.base]'(by omega)).init)) } } : Path)) d2 d1 ps) :
    ExOK M c p L shared tg m0 stop pa d d1 ps := by
  obtain ⟨hsub, hobl⟩ := step_ext hstep
  let ls := (Array.range n).map fun i => ({ space := asS, alloc := alS, off := oS + i } : Loc)
  let aD := th1.priv.allocs[alD - th1.priv.base]'(by omega)
  let bytes' := (List.range n).foldl (fun m i => m.insert (oD + i) bl.toArray[i]!) aD.bytes
  let init' := (List.range n).foldl (fun s i => s.insert (oD + i)) aD.init
  obtain ⟨hcr1, hcr2, hcr3, hcr4⟩ := addConstReads_spec ls pa.reads pa.rcond
  obtain ⟨s2, hbl_len, vbl⟩ := DM.mapM_ok
    (fun (l : Loc) (a : Arg) (d : Dag) => ∀ (V : Nat → PBV) (mf : Loc → UInt8), d.Cons V m0 mf →
      ∀ Mm, MemOK V m0 tg (PView pa shared) Mm → (Mm l).toNat = (a.val V 8).toNat)
    (fun l d a d' e => byte_val hinit e)
    (fun _ _ _ _ hp hs V mf hc => hp V mf (Dag.Cons.mono hs hc)) _ _ _ _ hbl
  have hbl_n : bl.length = n := by simpa [ls] using hbl_len
  have e0 : Ext pa { pa with obls := obls', reads := (addConstReads ls pa.reads pa.rcond).1, rcond := (addConstReads ls pa.reads pa.rcond).2, th := { th1 with priv := th1.priv.setBytes alD bytes' init' } } :=
    ⟨⟨#[], by simp⟩, hobl, fun _ h => h, hcr1,
      fun _ h => h, id⟩
  obtain ⟨s1, hext, hall⟩ := IH
  refine ⟨hsub.trans (s2.trans s1), fun q hq => ⟨e0.trans (hext q hq).1, (hext q hq).2⟩, fun V mf hV => ?_⟩
  obtain ⟨cov, pw, hwm, fol⟩ := hall V mf hV
  refine ⟨cov, pw, fun q hq l => ⟨(hwm q hq l).1, fun hl => (hwm q hq l).2 (hcr3 V l hl)⟩, fun q hq hpc hob hnf th Mm hth hmem hw hcont => ?_⟩
  obtain ⟨⟨hn0, hn64, hrest⟩, hlt⟩ := step_follow hc hcap hstep hsteps (s2.trans s1) hV
    (fun y hy => hob y ((hext q hq).1.obls y hy)) hth
  have hsh_ex : (c.L.info (.int 8)).toOption.map (·.alloc) = some 1 ∧
      ∃ t' name rty vs line w,
        Eval.step (Concrete.ops c.L c.ftz) (yprog p) GroupEval.noHook th.t th.pm () =
          .stop (.call name rty vs line) t' th.pm () ∧
        (name.startsWith "llvm.memcpy" = true ∨ name.startsWith "llvm.memmove" = true) ∧
        name.startsWith "llvm.memset" = false ∧ notOtherCall name ∧
        vs[0]? = some (.ptr 0 ⟨alD, ((Arg.imm oD).val V 64).toInt⟩) ∧
        vs[1]? = some (.ptr asS ⟨alS, ((Arg.imm oS).val V 64).toInt⟩) ∧
        vs[2]? = some (.int w (UInt64.ofNat n)) ∧
        ThOK V th1 t' th.pm := by
    cases asS with
    | zero => omega
    | succ asS' => exact ⟨hrest.2.2.2.1 (by simp), hrest.2.2.2.2⟩
  obtain ⟨hi8, t', name, rty, vs, line, w, he, hmc_sw, hnms, hno, h0, h1, h2, hok⟩ := hsh_ex
  rw [imm_toInt hoD] at h0
  rw [imm_toInt hoS] at h1
  have hnl := GroupLink.next_memcpy_sp (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz)
    L.cap hth.stage hth.spin hth.cap hlt he hmc_sw hnms hno (fun _ => rfl) (fun _ => rfl)
    h0 h1 h2 hn0 hn64 hasS hasS3 (by omega)
  have hlr := GroupLink.load_run (nxOf M c p L.cap) (n := n) hn0 ⟨asS, alS, ((oS : Int)).toNat⟩ line
    { th with t := t', pm := th.pm }
    (fun (th : CTh) (bs : ByteArray) =>
      match (Concrete.codec c.L c.ftz).dec (GroupEval.bytesTy n) bs >>=
          fun v => (Concrete.ops c.L c.ftz).store th.pm (GroupEval.bytesTy n) v (.ptr 0 ⟨alD, (oD : Int)⟩) none with
      | .ok pm => GroupEval.resumed { th with pm } none
      | .error f => GroupEval.failed th f line) Mm
  let bsRead : ByteArray := ⟨((List.range n).map fun i => Mm ((⟨asS, alS, ((oS : Int)).toNat⟩ : Loc).add i)).toArray⟩
  have hadd : ∀ i, (⟨asS, alS, ((oS : Int)).toNat⟩ : Loc).add i = ⟨asS, alS, oS + i⟩ := fun i => by simp [Loc.add]
  obtain ⟨hin, hout⟩ := priv_foldl_insert aD.bytes oD (fun i => bl.toArray[i]!) n
  have hin' : ∀ i < n, ((bytes'.getD (oD + i) (.imm 0)).val V 8).toNat = (bsRead.data[i]!).toNat := fun i hi => by
    rw [hin i hi, getElem!_pos bl.toArray i (by simpa [hbl_n] using hi),
        getElem!_pos bsRead.data i (by simp [bsRead, hi])]
    have hvi := vbl i (by omega) (by simp [hi]) V mf (hV.mono s1) Mm hmem
    have hlsi : ls.toList[i]'(by simp [ls, hi]) = ⟨asS, alS, oS + i⟩ := by simp [ls]
    rw [hlsi] at hvi
    simp only [bsRead, List.getElem_toArray, List.getElem_map, List.getElem_range]
    rw [hadd]
    exact hvi.symm
  obtain ⟨vC, pm', hdec, hst', hpr'⟩ := priv_storeBytes_ok hok.priv c.L hi8 c.ftz
    (bs := bsRead) (by simp [bsRead, ByteArray.size]) hloD hhiD hlvD hbD hin'
    (fun j _ hj => by rw [hout j hj])
    (fun j _ hj hmem => priv_foldl_init aD.init oD n j hmem hj)
  have hcont_eq : (match (Concrete.codec c.L c.ftz).dec (GroupEval.bytesTy n) bsRead >>=
        fun v => (Concrete.ops c.L c.ftz).store ({ th with t := t', pm := th.pm } : CTh).pm (GroupEval.bytesTy n) v (.ptr 0 ⟨alD, (oD : Int)⟩) none with
      | .ok pm => GroupEval.resumed { ({ th with t := t', pm := th.pm } : CTh) with pm } none
      | .error f => GroupEval.failed { th with t := t', pm := th.pm } f line) =
      GroupEval.resumed { th with t := t', pm := pm' } none := by
    simp only [bind, Except.bind, hdec, hst']
  dsimp only at hlr
  rw [hcont_eq] at hlr
  have hg2 : GThOK V { th1 with priv := th1.priv.setBytes alD bytes' init' }
      (GroupEval.resumed { th with t := t', pm := pm' } none) :=
    gth_resumed_none hth ⟨hok.fn, hok.pc, hok.regs, hok.allocs, hok.rdst, hok.stack, hok.depth, hok.steps, hpr'⟩
      (lane_of_stop hth he (step_lane hstep))
  obtain ⟨_, k, x', M', W, R, hst, hW, hR, hB, hM, hun, hend⟩ := fol q hq hpc hob hnf _ Mm hg2 hmem hw hcont
  refine ⟨fun f hf => ?_, n + k, x', M', fun a => False ∨ W a,
    fun a => (∃ i < n, a = (⟨asS, alS, ((oS : Int)).toNat⟩ : Loc).add i) ∨ R a,
    ?_, ?_, ?_, ?_, hM, hun, hend⟩
  · cases f with
    | zero => omega
    | succ f' =>
      dsimp only [yprog]
      exact GroupLink.go_memcpy_sp (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz)
        L.cap hth.stage hth.spin hth.cap hlt he hmc_sw hnms hno (fun _ => rfl) (fun _ => rfl)
        h0 h1 h2 hn0 hn64 hasS hasS3 (by omega) f'
  · unfold nxOf at hst hlr ⊢
    rw [hnl]
    refine GroupLink.Steps.trans _ ?_ hst
    refine Eq.mp (congrArg (fun k => GroupLink.Steps (Phases.proj (kstep (GroupEval.next (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz) L.cap)))
      ({ y := Group.Yield.load ⟨asS, alS, ((oS : Int)).toNat⟩ n line { th with t := t', pm := th.pm } k, i := 0, acc := #[] }, Mm)
      n ({ y := GroupEval.next (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz) L.cap (GroupEval.resumed { th with t := t', pm := pm' } none), i := 0, acc := #[] }, Mm)
      (fun _ => False) (fun a => ∃ i < n, a = (⟨asS, alS, ((oS : Int)).toNat⟩ : Loc).add i)) ?_) hlr
    funext th' bs'
    cases ((Concrete.codec c.L c.ftz).dec (GroupEval.bytesTy n) bs' >>=
      fun v => (Concrete.ops c.L c.ftz).store th'.pm (GroupEval.bytesTy n) v (.ptr 0 ⟨alD, (oD : Int)⟩) none) <;> rfl
  · rintro a (h | h)
    · exact h.elim
    · exact hW a h
  · rintro a (⟨i, hi, rfl⟩ | h)
    · rw [hadd]
      have hmem_ls : ({ space := asS, alloc := alS, off := oS + i } : Loc) ∈ ls := by simp [ls]; omega
      exact .inl ⟨(hext q hq).1.reads _ (hcr2 _ hmem_ls), (hwm q hq _).2 (hcr4 V _ hmem_ls)⟩
    · exact hR a h
  · rintro a ((h | h) | (⟨i, hi, rfl⟩ | h))
    · exact h.elim
    · exact hB a (.inl h)
    · exact ⟨SS, hSS, by simp [Loc.add]; omega⟩
    · exact hB a (.inr h)

/-- `explore` after shared-to-shared `llvm.memcpy`/`memmove`. -/
theorem ex_memcpy_ss (hc : ProgOK c p) (hcap : 0 < L.cap) (hinit : InitOK init tg m0)
    {pa : Path} {d d' d2 d1 : Dag} {ps : Array (Path × PEnd)} {asD alD oD asS alS oS n SD SS : Nat}
    {th1 : STh} {obls' : Array (Arg × String)} {bl : List Arg}
    (hstep : (step c pa.th).run { dag := d, obls := pa.obls } =
      .ok (.memcpy (.ptr asD alD (.imm oD)) (.ptr asS alS (.imm oS)) n th1, { dag := d', obls := obls' }))
    (hsteps : ¬ 2 * pa.th.steps > L.cap)
    (hasS : 0 < asS) (hasS3 : asS ≤ 3) (hSS : L.sizes.get? (asS, alS) = some SS)
    (hasD : 0 < asD) (hasD3 : asD ≤ 3) (hSD : L.sizes.get? (asD, alD) = some SD)
    (hoD : oD < 2 ^ 63) (hoS : oS < 2 ^ 63) (hoSS : oS + n ≤ SS) (hoDS : oD + n ≤ SD)
    (hbl : (((Array.range n).map fun i => ({ space := asS, alloc := alS, off := oS + i } : Loc)).toList.mapM
      ({ pa with obls := obls' }.byte shared init)).run d' = .ok (bl, d2))
    (IH : ExOK M c p L shared tg m0 stop
      (let (r, rc) := addConstReads ((Array.range n).map fun i => ({ space := asS, alloc := alS, off := oS + i } : Loc)) pa.reads pa.rcond
       Path.stored ({ pa with obls := obls', reads := r, rcond := rc } : Path)
        th1 obls' bl.toArray asD alD oD n) d2 d1 ps) :
    ExOK M c p L shared tg m0 stop pa d d1 ps := by
  obtain ⟨hsub, hobl⟩ := step_ext hstep
  let ls := (Array.range n).map fun i => ({ space := asS, alloc := alS, off := oS + i } : Loc)
  obtain ⟨hcr1, hcr2, hcr3, hcr4⟩ := addConstReads_spec ls pa.reads pa.rcond
  let p1 : Path := { pa with obls := obls', reads := (addConstReads ls pa.reads pa.rcond).1, rcond := (addConstReads ls pa.reads pa.rcond).2 }
  let p2 : Path := p1.stored th1 obls' bl.toArray asD alD oD n
  obtain ⟨s2, hbl_len, vbl⟩ := DM.mapM_ok
    (fun (l : Loc) (a : Arg) (d : Dag) => ∀ (V : Nat → PBV) (mf : Loc → UInt8), d.Cons V m0 mf →
      ∀ Mm, MemOK V m0 tg (PView pa shared) Mm → (Mm l).toNat = (a.val V 8).toNat)
    (fun l d a d' e => byte_val hinit e)
    (fun _ _ _ _ hp hs V mf hc => hp V mf (Dag.Cons.mono hs hc)) _ _ _ _ hbl
  have hbl_n : bl.length = n := by simpa [ls] using hbl_len
  obtain ⟨F1, F2, F3, F4, F5, F6, F7⟩ := storeFold_spec bl.toArray asD alD oD pa.writes pa.worder pa.wcond n
  have e0 : Ext pa p2 :=
    ⟨⟨#[], by simp [p2, p1, Path.stored]⟩, hobl, F3, hcr1,
      fun _ h => h, fun hw => (F5 hw).2⟩
  obtain ⟨s1, hext, hall⟩ := IH
  refine ⟨hsub.trans (s2.trans s1), fun q hq => ⟨e0.trans (hext q hq).1, (hext q hq).2⟩, fun V mf hV => ?_⟩
  obtain ⟨cov, pw, hwm, fol⟩ := hall V mf hV
  have hwc_step : ∀ l, holds V (pa.wcond.getD l (.imm 0)) →
      holds V (p2.wcond.getD l (.imm 0)) := by
    intro l hl
    by_cases ha : ∃ i < n, l = sloc asD alD oD i
    · obtain ⟨i, hi, rfl⟩ := ha
      rw [show p2.wcond.getD (sloc asD alD oD i) (.imm 0) = .imm 1 from getD_of_get? (F6 i hi)]
      exact holds_one V
    · have hne : ∀ i < n, l ≠ sloc asD alD oD i := fun i hi e => ha ⟨i, hi, e⟩
      simp only [p2, p1, Path.stored, Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?,
        F7 l hne] at hl ⊢
      exact hl
  refine ⟨cov, pw, fun q hq l => ⟨fun hl => (hwm q hq l).1 (hwc_step l hl), fun hl => (hwm q hq l).2 (hcr3 V l hl)⟩,
    fun q hq hpc hob hnf th Mm hth hmem hw hcont => ?_⟩
  obtain ⟨⟨hn0, hn64, hrest⟩, hlt⟩ := step_follow hc hcap hstep hsteps (s2.trans s1) hV
    (fun y hy => hob y ((hext q hq).1.obls y hy)) hth
  have hsh_ex : ∃ t' name rty vs line w,
      Eval.step (Concrete.ops c.L c.ftz) (yprog p) GroupEval.noHook th.t th.pm () =
        .stop (.call name rty vs line) t' th.pm () ∧
      (name.startsWith "llvm.memcpy" = true ∨ name.startsWith "llvm.memmove" = true) ∧
      name.startsWith "llvm.memset" = false ∧ notOtherCall name ∧
      vs[0]? = some (.ptr asD ⟨alD, ((Arg.imm oD).val V 64).toInt⟩) ∧
      vs[1]? = some (.ptr asS ⟨alS, ((Arg.imm oS).val V 64).toInt⟩) ∧
      vs[2]? = some (.int w (UInt64.ofNat n)) ∧
      ThOK V th1 t' th.pm := by
    cases asD with
    | zero => omega
    | succ asD' => exact hrest.2.2.2.2
  obtain ⟨t', name, rty, vs, line, w, he, hmc_sw, hnms, hno, h0, h1, h2, hok⟩ := hsh_ex
  rw [imm_toInt hoD] at h0
  rw [imm_toInt hoS] at h1
  have hnl := GroupLink.next_memcpy_ss (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz)
    L.cap hth.stage hth.spin hth.cap hlt he hmc_sw hnms hno (fun _ => rfl) (fun _ => rfl)
    h0 h1 h2 hn0 hn64 hasD hasD3 (by omega) hasS hasS3 (by omega)
  let cont := fun (th : CTh) (bs : ByteArray) =>
    { th with stage := .stores (GroupEval.storesOf ⟨asD, alD, ((oD : Int)).toNat⟩ n bs) line }
  have hlr := GroupLink.load_run (nxOf M c p L.cap) (n := n) hn0 ⟨asS, alS, ((oS : Int)).toNat⟩ line
    { th with t := t', pm := th.pm } cont Mm
  let bsRead : ByteArray := ⟨((List.range n).map fun i => Mm ((⟨asS, alS, ((oS : Int)).toNat⟩ : Loc).add i)).toArray⟩
  have haddS : ∀ i, (⟨asS, alS, ((oS : Int)).toNat⟩ : Loc).add i = ⟨asS, alS, oS + i⟩ := fun i => by simp [Loc.add]
  have hbsRead_sz : bsRead.size = n := by simp [bsRead, ByteArray.size]
  have hstoresOf : GroupEval.storesOf ⟨asD, alD, ((oD : Int)).toNat⟩ n bsRead =
      [(⟨asD, alD, ((oD : Int)).toNat⟩, bsRead)] := by
    simp [GroupEval.storesOf, hbsRead_sz]
  let thMid : CTh := { th with t := t', pm := th.pm, stage := .stores [(⟨asD, alD, ((oD : Int)).toNat⟩, bsRead)] line }
  have hcont_eq : cont { th with t := t', pm := th.pm } bsRead = thMid := by
    simp only [cont, hstoresOf, thMid]
  rw [hcont_eq] at hlr
  have hns := GroupLink.next_stores_one (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz) L.cap
    (th := thMid) rfl hth.spin
  have hsr := GroupLink.store_run (nxOf M c p L.cap) (bs := bsRead) (by omega)
    ⟨asD, alD, ((oD : Int)).toNat⟩ line (GroupEval.resumed thMid none) Mm
  have hstepLS : GroupLink.Steps (Phases.proj (kstep (nxOf M c p L.cap)))
      (⟨nxOf M c p L.cap th, 0, #[]⟩, Mm) (n + bsRead.size)
      (⟨nxOf M c p L.cap (GroupEval.resumed thMid none), 0, #[]⟩,
        writeN Mm ⟨asD, alD, ((oD : Int)).toNat⟩ bsRead bsRead.size)
      (fun a => False ∨ ∃ i < bsRead.size, a = (⟨asD, alD, ((oD : Int)).toNat⟩ : Loc).add i)
      (fun a => (∃ i < n, a = (⟨asS, alS, ((oS : Int)).toNat⟩ : Loc).add i) ∨ False) := by
    unfold nxOf
    rw [hnl]
    refine GroupLink.Steps.trans _ hlr ?_
    change GroupLink.Steps _ (({ y := nxOf M c p L.cap thMid, i := 0, acc := #[] } : MTh CTh M), Mm) _ _ _ _
    unfold nxOf; rw [hns]
    exact hsr
  have hg2 : GThOK V th1 (GroupEval.resumed thMid none) :=
    gth_resumed_none hth hok (lane_of_stop hth he (step_lane hstep))
  have hw2 : WInv p2 := (F5 hw).2
  have hmem2 : MemOK V m0 tg (PView p2 shared) (writeN Mm ⟨asD, alD, ((oD : Int)).toNat⟩ bsRead bsRead.size) := by
    intro a
    by_cases ha : ∃ i < n, a = sloc asD alD oD i
    · obtain ⟨i, hi, rfl⟩ := ha
      have : PView p2 shared (sloc asD alD oD i) = some bl.toArray[i]! := by
        simp only [PView, p2, p1, Path.stored]; rw [F1 i hi]; rfl
      rw [this]; simp only
      rw [← loc_add_sloc, GroupLink.writeN_at _ _ _ (by omega),
          getElem!_pos bsRead.data i (by simp [bsRead, hi]),
          getElem!_pos bl.toArray i (by simpa [hbl_n] using hi)]
      have hvi := vbl i (by omega) (by simp [hi]) V mf (hV.mono s1) Mm hmem
      have hlsi : ls.toList[i]'(by simp [ls, hi]) = ⟨asS, alS, oS + i⟩ := by simp [ls]
      rw [hlsi] at hvi
      simp only [bsRead, List.getElem_toArray, List.getElem_map, List.getElem_range]
      rw [haddS]
      exact hvi
    · have hne : ∀ i < n, a ≠ sloc asD alD oD i := fun i hi e => ha ⟨i, hi, e⟩
      have : PView p2 shared a = PView pa shared a := by
        simp only [PView, p2, p1, Path.stored]; rw [F2 a hne]
      rw [this, GroupLink.writeN_off _ _ _ fun i hi e => hne i (by omega) (e.trans (loc_add_sloc ..))]
      exact hmem a
  obtain ⟨_, k, x', M', W, R, hst, hW, hR, hB, hM, hun, hend⟩ := fol q hq hpc hob hnf _ _ hg2 hmem2 hw2 hcont
  have hwo : ∀ i < n, sloc asD alD oD i ∈ q.1.worder := fun i hi =>
    (hext q hq).1.worder _ ((F5 hw).1 i hi)
  refine ⟨fun f hf => ?_, (n + bsRead.size) + k, x', M',
    fun a => (False ∨ ∃ i < bsRead.size, a = (⟨asD, alD, ((oD : Int)).toNat⟩ : Loc).add i) ∨ W a,
    fun a => ((∃ i < n, a = (⟨asS, alS, ((oS : Int)).toNat⟩ : Loc).add i) ∨ False) ∨ R a,
    GroupLink.Steps.trans _ hstepLS hst, ?_, ?_, ?_, hM, ?_, hend⟩
  · cases f with
    | zero => omega
    | succ f' =>
      dsimp only [yprog]
      exact GroupLink.go_memcpy_ss (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz)
        L.cap hth.stage hth.spin hth.cap hlt he hmc_sw hnms hno (fun _ => rfl) (fun _ => rfl)
        h0 h1 h2 hn0 hn64 hasD hasD3 (by omega) hasS hasS3 (by omega) f'
  · rintro a ((h | ⟨i, hi, rfl⟩) | h)
    · exact h.elim
    · rw [loc_add_sloc]
      refine ⟨hwo i (by omega), (hwm q hq _).1 ?_⟩
      rw [show p2.wcond.getD (sloc asD alD oD i) (.imm 0) = .imm 1 from getD_of_get? (F6 i (by omega))]
      exact holds_one V
    · exact hW a h
  · rintro a ((⟨i, hi, rfl⟩ | h) | h)
    · rw [haddS]
      have hmem_ls : ({ space := asS, alloc := alS, off := oS + i } : Loc) ∈ ls := by simp [ls]; omega
      exact .inl ⟨(hext q hq).1.reads _ (hcr2 _ hmem_ls), (hwm q hq _).2 (hcr4 V _ hmem_ls)⟩
    · exact h.elim
    · exact hR a h
  · rintro a (((h | ⟨i, hi, rfl⟩) | h) | ((⟨i, hi, rfl⟩ | h) | h))
    · exact h.elim
    · exact ⟨SD, hSD, by simp [Loc.add]; omega⟩
    · exact hB a (.inl h)
    · exact ⟨SS, hSS, by simp [Loc.add]; omega⟩
    · exact h.elim
    · exact hB a (.inr h)
  · intro a ha
    rw [hun a ha, GroupLink.writeN_off]
    intro i hi e
    exact ha (e ▸ (loc_add_sloc .. ▸ hwo i (by omega)))

/-- `explore` ending in a fault after extending the path (e.g., reads during `memcpy`). -/
theorem ex_fault {pa p1 : Path} {d d2 : Dag} {why : String}
    (hs : d.Sub d2) (he : Ext pa p1) (hcond : p1.conds = pa.conds) (hwc : p1.wcond = pa.wcond)
    (hrc : ∀ V l, holds V (pa.rcond.getD l (.imm 0)) → holds V (p1.rcond.getD l (.imm 0))) :
    ExOK M c p L shared tg m0 stop pa d d2 #[pathFault p1 why] :=
  ⟨hs, fun q hq => by
      simp only [Array.mem_singleton] at hq; subst hq
      exact ⟨he, ⟨(fun _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩⟩,
   fun V mf _ => ⟨fun hpc => ⟨pathFault p1 why, by simp, fun x hx => hpc x (hcond ▸ hx)⟩,
     by simp,
     fun q hq l => by
       simp only [Array.mem_singleton] at hq; subst hq
       exact ⟨fun hl => hwc.symm ▸ hl, hrc V l⟩,
     fun q hq _ _ hnf => by simp only [Array.mem_singleton] at hq; subst hq; exact (hnf why rfl).elim⟩⟩

end Explore

section Matrix
variable {M : Type} [Inhabited M] {c : Code} {p : Eval.Prog} {L : Launch}
variable {init : Loc → DM Arg} {tg : Loc → Bool} {m0 : Loc → UInt8} {shared : Std.HashMap Loc Arg}

private theorem svsOK_rep_unset (V : Nat → PBV) :
    ∀ (k : Nat) (vs : List Val), vs.length = k → SVsOK V (List.replicate k SV.unset) vs
  | 0, [], _ => trivial
  | k + 1, _ :: vs, h => ⟨trivial, svsOK_rep_unset V k vs (by simp at h; omega)⟩
  | 0, _ :: _, h => by simp at h
  | k + 1, [], h => by simp at h

theorem matLoadElem_err {shared : Std.HashMap Loc Arg} {init : Loc → DM Arg}
    {as al S n : Nat} {mk : Arg → DM SV} {off : Arg} {pa : Path} {why : String} {d d' : Dag}
    (h : (matLoadElem shared init as al S n mk off pa).run d = .ok (.error why, d')) : d = d' := by
  unfold matLoadElem at h
  cases off with
  | imm o =>
    dsimp only at h
    split at h
    · exact (DM.pure_ok h).2.symm
    split at h
    · exact (DM.pure_ok h).2.symm
    obtain ⟨_, _, _, h⟩ := DM.bind_ok h
    obtain ⟨_, _, _, h⟩ := DM.bind_ok h
    obtain ⟨_, _, _, h⟩ := DM.bind_ok h
    cases (DM.pure_ok h).1
  | node _ =>
    dsimp only at h
    split at h
    · exact (DM.pure_ok h).2.symm
    obtain ⟨_, _, _, h⟩ := DM.bind_ok h
    obtain ⟨_, _, _, h⟩ := DM.bind_ok h
    obtain ⟨_, _, _, h⟩ := DM.bind_ok h
    obtain ⟨_, _, _, h⟩ := DM.bind_ok h
    cases (DM.pure_ok h).1

theorem matStoreElem_err {shared : Std.HashMap Loc Arg} {init : Loc → DM Arg}
    {as al S n : Nat} {ety : Ty} {v : SV} {off : Arg} {pa : Path} {why : String} {d d' : Dag}
    (h : (matStoreElem shared init as al S n ety v off pa).run d = .ok (.error why, d')) : d = d' := by
  unfold matStoreElem at h
  cases off with
  | imm o =>
    dsimp only at h
    split at h
    · exact (DM.pure_ok h).2.symm
    split at h
    · exact (DM.pure_ok h).2.symm
    obtain ⟨_, _, _, h⟩ := DM.bind_ok h
    cases (DM.pure_ok h).1
  | node _ =>
    dsimp only at h
    split at h
    · exact (DM.pure_ok h).2.symm
    obtain ⟨_, _, _, h⟩ := DM.bind_ok h
    obtain ⟨_, _, _, h⟩ := DM.bind_ok h
    obtain ⟨_, _, _, h⟩ := DM.bind_ok h
    cases (DM.pure_ok h).1

theorem ex_fault_gen {stop : Option (Nat × Nat × Nat)} {pa p1 : Path} {d d2 : Dag} {why : String}
    (hs : d.Sub d2) (he : Ext pa p1) (hcond : p1.conds = pa.conds)
    (hwc : ∀ V mf, d2.Cons V m0 mf → ∀ l, holds V (pa.wcond.getD l (.imm 0)) → holds V (p1.wcond.getD l (.imm 0)))
    (hrc : ∀ V mf, d2.Cons V m0 mf → ∀ l, holds V (pa.rcond.getD l (.imm 0)) → holds V (p1.rcond.getD l (.imm 0))) :
    ExOK M c p L shared tg m0 stop pa d d2 #[pathFault p1 why] :=
  ⟨hs, fun q hq => by
      simp only [Array.mem_singleton] at hq; subst hq
      exact ⟨he, ⟨(fun _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩⟩,
   fun V mf hV => ⟨fun hpc => ⟨pathFault p1 why, by simp, fun x hx => hpc x (hcond ▸ hx)⟩,
     by simp,
     fun q hq l => by
       simp only [Array.mem_singleton] at hq; subst hq
       exact ⟨hwc V mf hV l, hrc V mf hV l⟩,
     fun q hq _ _ hnf => by simp only [Array.mem_singleton] at hq; subst hq; exact (hnf why rfl).elim⟩⟩

/-- Soundness of one element load of `simdgroup_matrix_8x8_load` (`matLoadElem`). -/
theorem matLoadElem_ok (hinit : InitOK init tg m0)
    {pa pl : Path} {ety : Ty} {mk : Arg → DM SV} {as al S n : Nat} {off : Arg}
    {sv : SV} {d d' : Dag}
    (hS : S ≤ 2 ^ 63) (hsc : scalarOf ety = some (n, mk))
    (hrun : (matLoadElem shared init as al S n mk off pa).run d = .ok (.ok (sv, pl), d')) :
    d.Sub d' ∧ Ext pa pl ∧
    pl.th = pa.th ∧ pl.conds = pa.conds ∧ pl.writes = pa.writes ∧
    pl.worder = pa.worder ∧ pl.wcond = pa.wcond ∧
    (∀ V mf, d'.Cons V m0 mf → ∀ l, holds V (pa.rcond.getD l (.imm 0)) → holds V (pl.rcond.getD l (.imm 0))) ∧
    ∀ V mf, d'.Cons V m0 mf → (∀ o ∈ pl.obls, holds V o.1) →
      ∀ Mm, MemOK V m0 tg (PView pa shared) Mm →
        ∃ (o0 : Nat) (val : Val), (off.val V 64).toInt = (o0 : Int) ∧ o0 + n ≤ S ∧
          (∀ i < n, ({ space := as, alloc := al, off := o0 + i } : Loc) ∈ pl.reads ∧
            holds V (pl.rcond.getD ⟨as, al, o0 + i⟩ (.imm 0))) ∧
          0 < n ∧ (Concrete.codec c.L c.ftz).size ety = n ∧
          (Concrete.codec c.L c.ftz).dec ety
            ⟨((List.range n).map fun i => Mm ((⟨as, al, o0⟩ : Loc).add i)).toArray⟩ = .ok val ∧
          SVOK V sv val := by
  unfold matLoadElem at hrun
  cases off with
  | imm o =>
    dsimp only at hrun
    split at hrun
    · obtain ⟨h, _⟩ := DM.pure_ok hrun; cases h
    split at hrun
    · obtain ⟨h, _⟩ := DM.pure_ok hrun; cases h
    rename_i ho63 hon
    obtain ⟨bl, d2, hbl, hrun⟩ := DM.bind_ok hrun
    obtain ⟨v0, d3, hcat, hrun⟩ := DM.bind_ok hrun
    obtain ⟨sv0, d4, hmk, hrun⟩ := DM.bind_ok hrun
    obtain ⟨hpair, rfl⟩ := DM.pure_ok hrun
    cases hpair
    obtain ⟨hn0, hnsz, smk, vmk⟩ := load_dec c.L c.ftz hsc hmk
    have hlen : ((Array.map (fun i => ({ space := as, alloc := al, off := o + i } : Loc))
        (Array.range n)).toList).length = n := by simp
    obtain ⟨sw, vw⟩ := word_val hinit (by omega) hbl hcat
    let lsL := (Array.range n).map fun i => ({ space := as, alloc := al, off := o + i } : Loc)
    obtain ⟨hcr1, hcr2, hcr3, hcr4⟩ := addConstReads_spec lsL pa.reads pa.rcond
    refine ⟨sw.trans smk, ⟨⟨#[], by simp⟩, fun _ h => h, fun _ h => h, hcr1, fun _ h => h, id⟩,
      rfl, rfl, rfl, rfl, rfl, fun V _ _ => hcr3 V, fun V mf hV _ Mm hm => ?_⟩
    have hadd : ∀ i, (⟨as, al, o⟩ : Loc).add i = ⟨as, al, o + i⟩ := fun _ => rfl
    have hval := vw V mf (hV.mono smk) Mm hm
    rw [hlen] at hval
    obtain ⟨val, hdec, hsv⟩ := vmk V m0 mf hV
      ⟨((List.range n).map fun i => Mm ((⟨as, al, o⟩ : Loc).add i)).toArray⟩
      (by simp [ByteArray.size]) (by rw [leNat_read]; simp only [hadd]; simpa [Function.comp_def] using hval.symm)
    refine ⟨o, val, imm_toInt (by omega), by omega, fun i hi => ?_, hn0, hnsz.symm, hdec, hsv⟩
    have hmem_ls : ({ space := as, alloc := al, off := o + i } : Loc) ∈ lsL := by simp [lsL]; omega
    exact ⟨hcr2 _ hmem_ls, hcr4 V _ hmem_ls⟩
  | node nid =>
    dsimp only at hrun
    split at hrun
    · obtain ⟨h, _⟩ := DM.pure_ok hrun; cases h
    rename_i hSn
    obtain ⟨⟨hitOf, more⟩, d3, hgen, hrun⟩ := DM.bind_ok hrun
    obtain ⟨acc, d5, hacc, hrun⟩ := DM.bind_ok hrun
    obtain ⟨sv0, d6, hmk, hrun⟩ := DM.bind_ok hrun
    obtain ⟨⟨r', rc'⟩, d7, hgr, hrun⟩ := DM.bind_ok hrun
    obtain ⟨hpair, rfl⟩ := DM.pure_ok hrun
    cases hpair
    obtain ⟨hn0, hnsz, smk, vmk⟩ := load_dec c.L c.ftz hsc hmk
    obtain ⟨Hit, sg, hh, hsel⟩ := gatherSel_ok (Nat.le_trans (Nat.div_mul_le_self S n) hS)
      hn0 (by omega) hgen
    have hh' : ∀ j d a d', (hitOf j).run d = .ok (a, d') → d.Sub d' ∧
        ∀ V mf, d'.Cons V m0 mf → (holds V a ↔ Hit V j) :=
      fun j d a d' e => let r := hh j d a d' e; ⟨r.1, fun V mf hc => r.2 V m0 mf hc⟩
    obtain ⟨sacc, hq, hv⟩ := gather_val (w := 8 * n) (m0 := m0) Hit
      (fun V j => BitVec.ofNat (8 * n) (leL ((List.range n).map fun i =>
        cb V m0 (PView pa shared) ⟨as, al, j * n + i⟩)))
      (fun j => ∀ i < n, PView pa shared ⟨as, al, j * n + i⟩ = none → tg ⟨as, al, j * n + i⟩ = false)
      hh' (fun j d a d' _ e => wordJ_val (loc := fun i => ⟨as, al, j * n + i⟩) hinit hn0 e) hacc
    obtain ⟨sgr, hgr1, hgr2, hgr3⟩ := gatherReads_ok (m0 := m0) Hit hh hgr
    refine ⟨sg.trans (sacc.trans (smk.trans sgr)),
      ⟨⟨#[], by simp⟩, fun o h => Array.mem_append.mpr (.inl h), fun _ h => h, hgr1, fun _ h => h, id⟩,
      rfl, rfl, rfl, rfl, rfl, fun V mf hV => (hgr3 V mf hV).1, fun V mf hV hob Mm hm => ?_⟩
    obtain ⟨j0, hj0, hhit0, hlt0, hoff⟩ := hsel V m0 mf (hV.mono (sacc.trans (smk.trans sgr)))
      (fun o h => hob o (Array.mem_append.mpr (.inr h)))
    have hj0n : j0 * n + n ≤ S := by
      have := Nat.div_mul_le_self S n
      have : (j0 + 1) * n ≤ S / n * n := Nat.mul_le_mul_right n hj0
      rw [Nat.succ_mul] at this; omega
    have hval0 := hv V mf (hV.mono (smk.trans sgr)) j0 hj0 hhit0 hlt0
    have hadd : ∀ i, (⟨as, al, j0 * n⟩ : Loc).add i = ⟨as, al, j0 * n + i⟩ := fun _ => rfl
    have hbyte_eq : ∀ i < n, cb V m0 (PView pa shared) ⟨as, al, j0 * n + i⟩ = (Mm ⟨as, al, j0 * n + i⟩).toNat := by
      intro i hi
      have htg0 := hq j0 hj0 i hi
      have hm0 := hm ⟨as, al, j0 * n + i⟩
      unfold cb
      cases hpv : PView pa shared ⟨as, al, j0 * n + i⟩ with
      | none => rw [hpv] at hm0; rw [hm0 (htg0 hpv)]
      | some a => rw [hpv] at hm0; exact hm0.symm
    have hle_eq : leL ((List.range n).map fun i => cb V m0 (PView pa shared) ⟨as, al, j0 * n + i⟩) =
        leL ((List.range n).map fun i => (Mm ((⟨as, al, j0 * n⟩ : Loc).add i)).toNat) := by
      congr 1; apply List.map_congr_left; intro i hi
      rw [hadd]; exact hbyte_eq i (List.mem_range.mp hi)
    have hlt_pow : leL ((List.range n).map fun i => cb V m0 (PView pa shared) ⟨as, al, j0 * n + i⟩) < 2 ^ (8 * n) := by
      have := leL_lt ((List.range n).map fun i => cb V m0 (PView pa shared) ⟨as, al, j0 * n + i⟩)
        (fun x hx => by
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
          rw [hbyte_eq i (List.mem_range.mp hi)]; exact UInt8.toNat_lt _)
      simpa using this
    have hacc_val : (acc.val V (8 * n)).toNat =
        GroupLink.leNat ⟨((List.range n).map fun i => Mm ((⟨as, al, j0 * n⟩ : Loc).add i)).toArray⟩ := by
      rw [leNat_read, hval0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_pow, hle_eq]
    obtain ⟨val, hdec, hsv⟩ := vmk V m0 mf (hV.mono sgr)
      ⟨((List.range n).map fun i => Mm ((⟨as, al, j0 * n⟩ : Loc).add i)).toArray⟩
      (by simp [ByteArray.size]) hacc_val.symm
    refine ⟨j0 * n, val, hoff, hj0n, fun i hi => ⟨hgr2 j0 hj0 i hi, (hgr3 V mf hV).2 j0 hj0 hhit0 i hi⟩,
      hn0, hnsz.symm, hdec, hsv⟩

/-- Soundness of one element store of `simdgroup_matrix_8x8_store` (`matStoreElem`). -/
theorem matStoreElem_ok (hinit : InitOK init tg m0)
    {pa ps : Path} {ety : Ty} {mk : Arg → DM SV} {as al S n : Nat} {sv : SV} {off : Arg}
    {d d' : Dag}
    (hS : S ≤ 2 ^ 63) (hsc : scalarOf ety = some (n, mk))
    (hrun : (matStoreElem shared init as al S n ety sv off pa).run d = .ok (.ok ps, d')) :
    d.Sub d' ∧ Ext pa ps ∧
    ps.th = pa.th ∧ ps.conds = pa.conds ∧ ps.reads = pa.reads ∧
    ps.rcond = pa.rcond ∧ ps.regions = pa.regions ∧
    (∀ V mf, d'.Cons V m0 mf → ∀ l, holds V (pa.wcond.getD l (.imm 0)) → holds V (ps.wcond.getD l (.imm 0))) ∧
    ∀ V mf, d'.Cons V m0 mf → (∀ o ∈ ps.obls, holds V o.1) →
      ∀ vc, SVOK V sv vc → ∀ Mm, MemOK V m0 tg (PView pa shared) Mm → WInv pa →
        ∃ (o0 : Nat) (bsC : ByteArray), (off.val V 64).toInt = (o0 : Int) ∧ o0 + n ≤ S ∧
          0 < bsC.size ∧ bsC.size = n ∧
          (Concrete.codec c.L c.ftz).enc ety vc = .ok bsC ∧
          bsC.size ≤ (Concrete.codec c.L c.ftz).size ety ∧
          (∀ i < n, ({ space := as, alloc := al, off := o0 + i } : Loc) ∈ ps.worder ∧
            holds V (ps.wcond.getD ⟨as, al, o0 + i⟩ (.imm 0))) ∧
          MemOK V m0 tg (PView ps shared) (writeN Mm ⟨as, al, o0⟩ bsC bsC.size) ∧
          (∀ a, a ∉ ps.worder → writeN Mm ⟨as, al, o0⟩ bsC bsC.size a = Mm a) := by
  unfold matStoreElem at hrun
  cases off with
  | imm o =>
    dsimp only at hrun
    split at hrun
    · obtain ⟨h, _⟩ := DM.pure_ok hrun; cases h
    split at hrun
    · obtain ⟨h, _⟩ := DM.pure_ok hrun; cases h
    rename_i ho63 hon
    obtain ⟨bs, d2, hbs, hrun⟩ := DM.bind_ok hrun
    obtain ⟨hpair, rfl⟩ := DM.pure_ok hrun
    cases hpair
    obtain ⟨aw, x, hty, hby⟩ := storeBytes_ok hsc hbs
    obtain ⟨hbsz, s2, vbs⟩ := bytesOf_val hby
    obtain ⟨F1, F2, F3, F4, F5, F6, F7⟩ := storeFold_spec bs as al o pa.writes pa.worder pa.wcond n
    have hfold_eq : (List.foldl (fun (w, wo, wc) i =>
        let l : Loc := { space := as, alloc := al, off := o + i }
        (w.insert l bs[i]!, if w.contains l then wo else wo.push l, wc.insert l (.imm 1)))
        (pa.writes, pa.worder, pa.wcond) (List.range n)) =
        List.foldl (storeStep bs as al o) (pa.writes, pa.worder, pa.wcond) (List.range n) := rfl
    refine ⟨s2, ⟨⟨#[], by simp⟩, fun _ h => h, F3, fun _ h => h, fun _ h => h, fun hw => (F5 hw).2⟩,
      rfl, rfl, rfl, rfl, rfl, ?_, fun V mf hV _ vc hvc Mm hmem hw => ?_⟩
    · intro V mf _ l hl
      change holds V ((List.foldl (storeStep bs as al o) (pa.writes, pa.worder, pa.wcond) (List.range n)).2.2.getD l (.imm 0))
      by_cases ha : ∃ i < n, l = sloc as al o i
      · obtain ⟨i, hi, rfl⟩ := ha
        rw [getD_of_get? (F6 i hi)]
        exact holds_one V
      · have hne : ∀ i < n, l ≠ sloc as al o i := fun i hi e => ha ⟨i, hi, e⟩
        simp only [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?, F7 l hne] at hl ⊢
        exact hl
    · obtain ⟨hn0, bsC, henc, hsize, hsz, hbyte⟩ := store_enc c.L c.ftz hty hbsz
        (fun i hi => vbs V m0 mf hV i hi) hvc
      have hadd_eq : ∀ i, (⟨as, al, o⟩ : Loc).add i = sloc as al o i := fun _ => rfl
      refine ⟨o, bsC, imm_toInt (by omega), by omega, by omega, hsize, henc, hsz, fun i hi => ?_, ?_, ?_⟩
      · refine ⟨(F5 hw).1 i hi, ?_⟩
        change holds V ((List.foldl (storeStep bs as al o) (pa.writes, pa.worder, pa.wcond) (List.range n)).2.2.getD (sloc as al o i) (.imm 0))
        rw [getD_of_get? (F6 i hi)]
        exact holds_one V
      · intro a
        by_cases ha : ∃ i < n, a = sloc as al o i
        · obtain ⟨i, hi, rfl⟩ := ha
          have hpv : PView { pa with
              writes := (List.foldl (storeStep bs as al o) (pa.writes, pa.worder, pa.wcond) (List.range n)).1,
              worder := (List.foldl (storeStep bs as al o) (pa.writes, pa.worder, pa.wcond) (List.range n)).2.1,
              wcond := (List.foldl (storeStep bs as al o) (pa.writes, pa.worder, pa.wcond) (List.range n)).2.2 }
              shared (sloc as al o i) = some bs[i]! := by
            simp only [PView]; rw [F1 i hi]; rfl
          rw [hfold_eq, hpv]; simp only
          rw [← hadd_eq, GroupLink.writeN_at _ _ _ (by omega), hbyte i hi]
        · have hne : ∀ i < n, a ≠ sloc as al o i := fun i hi e => ha ⟨i, hi, e⟩
          have hpv : PView { pa with
              writes := (List.foldl (storeStep bs as al o) (pa.writes, pa.worder, pa.wcond) (List.range n)).1,
              worder := (List.foldl (storeStep bs as al o) (pa.writes, pa.worder, pa.wcond) (List.range n)).2.1,
              wcond := (List.foldl (storeStep bs as al o) (pa.writes, pa.worder, pa.wcond) (List.range n)).2.2 }
              shared a = PView pa shared a := by
            simp only [PView]; rw [F2 a hne]
          rw [hfold_eq, hpv, GroupLink.writeN_off _ _ _ fun i hi e => hne i (by omega) (e.trans (hadd_eq i))]
          exact hmem a
      · intro a ha
        rw [GroupLink.writeN_off]
        intro i hi e
        exact ha (e ▸ (hadd_eq i ▸ (F5 hw).1 i (by omega)))
  | node nid =>
    dsimp only at hrun
    split at hrun
    · obtain ⟨h, _⟩ := DM.pure_ok hrun; cases h
    rename_i hSn
    obtain ⟨bs, d2, hbs, hrun⟩ := DM.bind_ok hrun
    obtain ⟨⟨hitOf, more⟩, d3, hgen, hrun⟩ := DM.bind_ok hrun
    obtain ⟨⟨w, wo, wc⟩, d4, hscat, hrun⟩ := DM.bind_ok hrun
    obtain ⟨hpair, rfl⟩ := DM.pure_ok hrun
    cases hpair
    obtain ⟨aw, x, hty, hby⟩ := storeBytes_ok hsc hbs
    obtain ⟨hbsz, s2, vbs⟩ := bytesOf_val hby
    have hn0 : 0 < n := by
      rcases hty with ⟨w, _, _, _, hw0, _, rfl⟩ | ⟨k, _, _, _, _, rfl⟩
      · omega
      · cases k <;> simp [FKind.bits]
    obtain ⟨Hit, sg, hh, hsel⟩ := selOf_ok (Nat.le_trans (Nat.div_mul_le_self S n) hS)
      hn0 (by omega) hgen
    obtain ⟨s4, hsc1, hsc2, hsc3⟩ := scatterStore_ok hinit Hit hh hscat
    refine ⟨s2.trans (sg.trans s4),
      ⟨⟨#[], by simp⟩, fun o h => Array.mem_append.mpr (.inl h), hsc1, fun _ h => h, fun _ h => h, fun hw => (hsc2 hw).2⟩,
      rfl, rfl, rfl, rfl, rfl, fun V mf hV => (hsc3 V mf hV).1,
      fun V mf hV hob vc hvc Mm hmem hw => ?_⟩
    obtain ⟨j0, hj0, hhit0, huniq, hoff⟩ := hsel V m0 mf (hV.mono s4)
      (fun o h => hob o (Array.mem_append.mpr (.inr h)))
    have hj0n : j0 * n + n ≤ S := by
      have := Nat.div_mul_le_self S n
      have : (j0 + 1) * n ≤ S / n * n := Nat.mul_le_mul_right n hj0
      rw [Nat.succ_mul] at this; omega
    obtain ⟨_, bsC, henc, hsize, hsz, hbyte⟩ := store_enc c.L c.ftz hty hbsz
      (fun i hi => vbs V m0 mf (hV.mono (sg.trans s4)) i hi) hvc
    obtain ⟨hwc_j0, hmem_j0⟩ := (hsc3 V mf hV).2 j0 hj0 hhit0 huniq
    obtain ⟨hmHit, hmOff⟩ := hmem_j0 Mm hmem
    have hadd_eq : ∀ i, (⟨as, al, j0 * n⟩ : Loc).add i = sloc as al (j0 * n) i := fun _ => rfl
    refine ⟨j0 * n, bsC, hoff, hj0n, by omega, hsize, henc, hsz,
      fun i hi => ⟨(hsc2 hw).1 j0 i ⟨hj0, hi⟩, hwc_j0 i hi ⟨hj0, hi⟩⟩, ?_, ?_⟩
    · intro a
      by_cases ha : ∃ i < n, a = sloc as al (j0 * n) i
      · obtain ⟨i, hi, rfl⟩ := ha
        obtain ⟨b, hb, hbv⟩ := hmHit i hi ⟨hj0, hi⟩
        have hpv : PView { pa with obls := pa.obls ++ more, writes := w, worder := wo, wcond := wc } shared
            (sloc as al (j0 * n) i) = some b := by
          simp only [PView]; rw [hb]; rfl
        rw [hpv]; simp only
        rw [← hadd_eq, GroupLink.writeN_at _ _ _ (by omega), hbyte i hi, hbv]
      · have hne : ∀ i < n, a ≠ sloc as al (j0 * n) i := fun i hi e => ha ⟨i, hi, e⟩
        have h1 := hmOff a fun i hi _ => hne i hi
        rw [GroupLink.writeN_off _ _ _ fun i hi e => hne i (by omega) (e.trans (hadd_eq i))]
        exact h1
    · intro a ha
      rw [GroupLink.writeN_off]
      intro i hi e
      exact ha (e ▸ (hadd_eq i ▸ (hsc2 hw).1 j0 i ⟨hj0, by omega⟩))

/-- `explore` after `air.simdgroup_matrix_8x8_load`. -/
theorem ex_matLoad (hc : ProgOK c p) (hcap : 0 < L.cap) (hinit : InitOK init tg m0)
    (hS : ∀ k S, L.sizes.get? k = some S → S ≤ 2 ^ 63)
    {stop : Option (Nat × Nat × Nat)}
    {pa p' p'' : Path} {d d' d1 d2 dEnd : Dag} {ps : Array (Path × PEnd)}
    {ety : Ty} {vn as al S n dst : Nat} {off0 off1 : Arg} {v0 v1 : SV} {th1 : STh}
    {obls' : Array (Arg × String)} {mk : Arg → DM SV}
    (hstep : (step c pa.th).run { dag := d, obls := pa.obls } =
      .ok (.matLoad ety vn (.ptr as al off0) (.ptr as al off1) dst th1, { dag := d', obls := obls' }))
    (hsteps : ¬ 2 * pa.th.steps > L.cap)
    (has : 0 < as) (has3 : as ≤ 3) (hvn : 2 ≤ vn)
    (hSz : L.sizes.get? (as, al) = some S)
    (hsc : scalarOf ety = some (n, mk))
    (hm0 : (matLoadElem shared init as al S n mk off0 { pa with obls := obls' }).run d' = .ok (.ok (v0, p'), d1))
    (hm1 : (matLoadElem shared init as al S n mk off1 p').run d1 = .ok (.ok (v1, p''), d2))
    (IH : ExOK M c p L shared tg m0 stop
      { p'' with th := { th1 with regs := th1.regs.setIfInBounds dst (SV.vec (v0 :: v1 :: List.replicate (vn - 2) .unset)) } }
      d2 dEnd ps) :
    ExOK M c p L shared tg m0 stop pa d dEnd ps := by
  obtain ⟨hsub, hobl0⟩ := step_ext hstep
  have hS' := hS _ _ hSz
  obtain ⟨s0, e1, _, hcond1, hwr1, hwo1, hwc1, hrc1, hsem0⟩ := matLoadElem_ok (c := c) hinit hS' hsc hm0
  obtain ⟨s1, e2, _, hcond2, hwr2, hwo2, hwc2, hrc2, hsem1⟩ := matLoadElem_ok (c := c) hinit hS' hsc hm1
  have e0 : Ext pa { pa with obls := obls' } :=
    ⟨⟨#[], by simp⟩, hobl0, fun _ h => h, fun _ h => h, fun _ h => h, id⟩
  let rv := SV.vec (v0 :: v1 :: List.replicate (vn - 2) .unset)
  let pl : Path := { p'' with th := { th1 with regs := th1.regs.setIfInBounds dst rv } }
  have e3 : Ext p'' pl := ⟨⟨#[], by simp [pl]⟩, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, id⟩
  have eAll : Ext pa pl := ((e0.trans e1).trans e2).trans e3
  obtain ⟨sEnd, hext, hall⟩ := IH
  refine ⟨hsub.trans (s0.trans (s1.trans sEnd)), fun q hq => ⟨eAll.trans (hext q hq).1, (hext q hq).2⟩,
    fun V mf hV => ?_⟩
  obtain ⟨cov, pw, hwm, fol⟩ := hall V mf hV
  refine ⟨fun h => cov (fun x hx => h x (by rw [show pl.conds = pa.conds from by simp [pl, hcond2, hcond1]] at hx; exact hx)),
    pw, fun q hq l => ⟨fun hl => (hwm q hq l).1 (by simp only [hwc2, hwc1]; exact hl),
      fun hl => (hwm q hq l).2 (hrc2 V mf (hV.mono sEnd) l (hrc1 V mf (hV.mono (s1.trans sEnd)) l hl))⟩,
    fun q hq hpc hob hnf th Mm hth hmem hw hcont => ?_⟩
  have hob_pl : ∀ o ∈ pl.obls, holds V o.1 := fun o h => hob o ((hext q hq).1.obls o h)
  have hob_p'' : ∀ o ∈ p''.obls, holds V o.1 := fun o h => hob_pl o (e3.obls o h)
  have hob_p' : ∀ o ∈ p'.obls, holds V o.1 := fun o h => hob_p'' o (e2.obls o h)
  have hob_step : ∀ o ∈ obls', holds V o.1 := fun o h => hob_p' o (e1.obls o h)
  obtain ⟨⟨_, _, t', name, rty, vs, line, as', al', off0', off1', d0, d1', he, hnl, hml, hrty, hp0, hp1,
      _, _, _, ⟨po, hvs0, hmat, hpo0, hpo1⟩, hok, hpend⟩, hlt⟩ :=
    step_follow hc hcap hstep hsteps (s0.trans (s1.trans sEnd)) hV hob_step hth
  cases hp0; cases hp1; subst hrty
  have hview0 : PView { pa with obls := obls' } shared = PView pa shared := rfl
  have hview1 : PView p' shared = PView pa shared := by funext l; simp [PView, hwr1]
  have hview2 : PView pl shared = PView pa shared := by funext l; simp [PView, pl, hwr2, hwr1]
  obtain ⟨o0, val0, hoff0, ho0S, hrd0, hn0, hnsz0, hdec0, hsv0⟩ :=
    hsem0 V mf (hV.mono (s1.trans sEnd)) hob_p' Mm (hview0 ▸ hmem)
  obtain ⟨o1, val1, hoff1, ho1S, hrd1, _, _, hdec1, hsv1⟩ :=
    hsem1 V mf (hV.mono sEnd) hob_p'' Mm (hview1 ▸ hmem)
  have hpo0_eq : po + d0 = (o0 : Int) := hpo0.trans hoff0
  have hpo1_eq : po + d1' = (o1 : Int) := hpo1.trans hoff1
  have hpo0_nn : 0 ≤ po + d0 := by omega
  have hpo1_nn : 0 ≤ po + d1' := by omega
  have htoNat0 : (po + d0).toNat = o0 := by omega
  have htoNat1 : (po + d1').toNat = o1 := by omega
  let l0 : Loc := ⟨as, al, o0⟩
  let l1 : Loc := ⟨as, al, o1⟩
  let thM2 : CTh := { th with t := t', pm := th.pm, stage := .mload ety vn line [l0, l1] #[] }
  let thM1 : CTh := { th with t := t', pm := th.pm, stage := .mload ety vn line [l1] #[val0] }
  let thM0 : CTh := { th with t := t', pm := th.pm, stage := .mload ety vn line [] #[val0, val1] }
  let valVec : Val := .vec (#[val0, val1] ++ Array.replicate (vn - 2) (.undef ety))
  let thRes : CTh := GroupEval.resumed { th with t := t', pm := th.pm } (some valVec)
  have hgo2 : ∀ k, GroupEval.next.go (M := M) (Concrete.ops c.L c.ftz) (Concrete.codec c.L c.ftz)
      L.cap { p with yieldShared := true } (k + 1) th =
      GroupEval.next.go (M := M) (Concrete.ops c.L c.ftz) (Concrete.codec c.L c.ftz)
      L.cap { p with yieldShared := true } k thM2 := fun k => by
    have h := GroupLink.go_matLoad (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz)
      L.cap hth.stage hth.spin hth.cap hlt he hnl hml hvs0 hmat has has3 hpo0_nn hpo1_nn k
    simpa only [thM2, l0, l1, htoNat0, htoNat1] using h
  have hgo1 : ∀ k, GroupEval.next.go (M := M) (Concrete.ops c.L c.ftz) (Concrete.codec c.L c.ftz)
      L.cap { p with yieldShared := true } (k + 1) thM2 =
      .load l0 ((Concrete.codec c.L c.ftz).size ety) line thM2 fun th bs =>
        let th := GroupEval.got (Concrete.codec c.L c.ftz) th line ((Concrete.codec c.L c.ftz).size ety) bs
        match (Concrete.codec c.L c.ftz).dec ety bs with
        | .ok v => { th with stage := .mload ety vn line [l1] (#[].push v) }
        | .error f => GroupEval.failed th f line := fun k =>
    GroupLink.go_mload_cons (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz)
      L.cap (th := thM2) hth.spin rfl k
  have hgo0 : ∀ k, GroupEval.next.go (M := M) (Concrete.ops c.L c.ftz) (Concrete.codec c.L c.ftz)
      L.cap { p with yieldShared := true } (k + 1) thM1 =
      .load l1 ((Concrete.codec c.L c.ftz).size ety) line thM1 fun th bs =>
        let th := GroupEval.got (Concrete.codec c.L c.ftz) th line ((Concrete.codec c.L c.ftz).size ety) bs
        match (Concrete.codec c.L c.ftz).dec ety bs with
        | .ok v => { th with stage := .mload ety vn line [] (#[val0].push v) }
        | .error f => GroupEval.failed th f line := fun k =>
    GroupLink.go_mload_cons (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz)
      L.cap (th := thM1) hth.spin rfl k
  have hgoNil : ∀ k, GroupEval.next.go (M := M) (Concrete.ops c.L c.ftz) (Concrete.codec c.L c.ftz)
      L.cap { p with yieldShared := true } (k + 1) thM0 =
      GroupEval.next.go (M := M) (Concrete.ops c.L c.ftz) (Concrete.codec c.L c.ftz)
      L.cap { p with yieldShared := true } k thRes := fun k =>
    GroupLink.go_mload_nil (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz)
      L.cap hth.spin (th := thM0) rfl k
  have hsvVec : SVOK V rv valVec := by
    simp only [rv, valVec, SVOK, Array.toList_append, Array.toList_replicate]
    exact ⟨hsv0, hsv1, svsOK_rep_unset V (vn - 2) _ (by simp)⟩
  have hgRes : GThOK V pl.th thRes :=
    gth_resumed_some hth hok hpend hsvVec (lane_of_stop hth he (step_lane hstep))
  have hw2 : WInv pl := by unfold WInv; simp only [pl, hwo2, hwo1, hwr2, hwr1]; exact hw
  obtain ⟨hgoRes, k, x', M', W, R, hst, hW, hR, hB, hM, hun, hend⟩ :=
    fol q hq hpc hob hnf thRes Mm hgRes (hview2 ▸ hmem) hw2 hcont
  have hts_res : thRes.t.steps = th.t.steps + 1 := by
    simp only [thRes, GroupEval.resumed, resume_some]
    exact GroupLink.steps_of_stop he
  have hnx0 : nxOf M c p L.cap thM0 = nxOf M c p L.cap thRes := by
    unfold nxOf GroupEval.next
    rw [hgoNil L.cap]
    exact hgoRes L.cap (by omega)
  have hlr0 := GroupLink.load_run (nxOf M c p L.cap) (n := (Concrete.codec c.L c.ftz).size ety)
    (by omega) l0 line thM2
    (fun th bs =>
      let th := GroupEval.got (Concrete.codec c.L c.ftz) th line ((Concrete.codec c.L c.ftz).size ety) bs
      match (Concrete.codec c.L c.ftz).dec ety bs with
      | .ok v => { th with stage := .mload ety vn line [l1] (#[].push v) }
      | .error f => GroupEval.failed th f line) Mm
  have hlr1 := GroupLink.load_run (nxOf M c p L.cap) (n := (Concrete.codec c.L c.ftz).size ety)
    (by omega) l1 line thM1
    (fun th bs =>
      let th := GroupEval.got (Concrete.codec c.L c.ftz) th line ((Concrete.codec c.L c.ftz).size ety) bs
      match (Concrete.codec c.L c.ftz).dec ety bs with
      | .ok v => { th with stage := .mload ety vn line [] (#[val0].push v) }
      | .error f => GroupEval.failed th f line) Mm
  rw [hnsz0] at hlr0 hlr1
  have hu0 : (Concrete.codec c.L c.ftz).uninit n
      ⟨((List.range n).map fun i => Mm (l0.add i)).toArray⟩ = false :=
    GroupLink.uninit_eq c.L c.ftz (by simp [ByteArray.size])
  have hu1 : (Concrete.codec c.L c.ftz).uninit n
      ⟨((List.range n).map fun i => Mm (l1.add i)).toArray⟩ = false :=
    GroupLink.uninit_eq c.L c.ftz (by simp [ByteArray.size])
  have hgot0 : GroupEval.got (Concrete.codec c.L c.ftz) thM2 line n
      ⟨((List.range n).map fun i => Mm (l0.add i)).toArray⟩ = thM2 := by
    simp [GroupEval.got, hu0]
  have hgot1 : GroupEval.got (Concrete.codec c.L c.ftz) thM1 line n
      ⟨((List.range n).map fun i => Mm (l1.add i)).toArray⟩ = thM1 := by
    simp [GroupEval.got, hu1]
  have hdec0' : (Concrete.codec c.L c.ftz).dec ety
      ⟨((List.range n).map fun i => Mm (l0.add i)).toArray⟩ = .ok val0 := by
    simpa [l0] using hdec0
  have hdec1' : (Concrete.codec c.L c.ftz).dec ety
      ⟨((List.range n).map fun i => Mm (l1.add i)).toArray⟩ = .ok val1 := by
    simpa [l1] using hdec1
  have hgo1_cap : GroupEval.next.go (M := M) (Concrete.ops c.L c.ftz) (Concrete.codec c.L c.ftz)
      L.cap { p with yieldShared := true } L.cap thM2 =
      .load l0 ((Concrete.codec c.L c.ftz).size ety) line thM2 fun th bs =>
        let th := GroupEval.got (Concrete.codec c.L c.ftz) th line ((Concrete.codec c.L c.ftz).size ety) bs
        match (Concrete.codec c.L c.ftz).dec ety bs with
        | .ok v => { th with stage := .mload ety vn line [l1] (#[].push v) }
        | .error f => GroupEval.failed th f line := by
    have h := hgo1 (L.cap - 1)
    rwa [show L.cap - 1 + 1 = L.cap by omega] at h
  have hstep0 : GroupLink.Steps (Phases.proj (kstep (nxOf M c p L.cap)))
      (⟨nxOf M c p L.cap th, 0, #[]⟩, Mm) n (⟨nxOf M c p L.cap thM1, 0, #[]⟩, Mm)
      (fun _ => False) (fun a => ∃ i < n, a = l0.add i) := by
    have hnxTh : nxOf M c p L.cap th =
        .load l0 n line thM2 fun th bs =>
          let th := GroupEval.got (Concrete.codec c.L c.ftz) th line n bs
          match (Concrete.codec c.L c.ftz).dec ety bs with
          | .ok v => { th with stage := .mload ety vn line [l1] (#[].push v) }
          | .error f => GroupEval.failed th f line := by
      unfold nxOf GroupEval.next
      rw [hgo2 L.cap, hgo1_cap, hnsz0]
    rw [hnxTh]
    have hpush0 : (#[] : Array Val).push val0 = #[val0] := rfl
    simpa only [hnsz0, hgot0, hdec0', hpush0, thM2, thM1] using hlr0
  have hstep1 : GroupLink.Steps (Phases.proj (kstep (nxOf M c p L.cap)))
      (⟨nxOf M c p L.cap thM1, 0, #[]⟩, Mm) n (⟨nxOf M c p L.cap thRes, 0, #[]⟩, Mm)
      (fun _ => False) (fun a => ∃ i < n, a = l1.add i) := by
    have hnxM1 : nxOf M c p L.cap thM1 =
        .load l1 n line thM1 fun th bs =>
          let th := GroupEval.got (Concrete.codec c.L c.ftz) th line n bs
          match (Concrete.codec c.L c.ftz).dec ety bs with
          | .ok v => { th with stage := .mload ety vn line [] (#[val0].push v) }
          | .error f => GroupEval.failed th f line := by
      unfold nxOf GroupEval.next; rw [hgo0 L.cap, hnsz0]
    rw [hnxM1, ← hnx0]
    have hpush1 : (#[val0] : Array Val).push val1 = #[val0, val1] := rfl
    simpa only [hnsz0, hgot1, hdec1', hpush1, thM1, thM0] using hlr1
  have hadd0 : ∀ i, l0.add i = ⟨as, al, o0 + i⟩ := fun i => by simp [l0, Loc.add]
  have hadd1 : ∀ i, l1.add i = ⟨as, al, o1 + i⟩ := fun i => by simp [l1, Loc.add]
  refine ⟨fun f hf => ?_, n + (n + k), x', M',
    fun a => False ∨ (False ∨ W a),
    fun a => (∃ i < n, a = l0.add i) ∨ ((∃ i < n, a = l1.add i) ∨ R a),
    GroupLink.Steps.trans _ hstep0 (GroupLink.Steps.trans _ hstep1 hst),
    ?_, ?_, ?_, hM, hun, hend⟩
  · cases f with
    | zero => omega
    | succ f1 =>
      cases f1 with
      | zero => omega
      | succ f2 =>
        dsimp only [yprog]
        rw [hgo2 (f2 + 1), hgo1 f2]
        unfold nxOf GroupEval.next
        rw [hgo2 L.cap, hgo1_cap]
  · rintro a (h | h | h)
    · exact h.elim
    · exact h.elim
    · exact hW a h
  · rintro a (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | h)
    · rw [hadd0]
      obtain ⟨hr, hrc⟩ := hrd0 i hi
      exact .inl ⟨(hext q hq).1.reads _ (e3.reads _ (e2.reads _ hr)),
        (hwm q hq _).2 (hrc2 V mf (hV.mono sEnd) _ hrc)⟩
    · rw [hadd1]
      obtain ⟨hr, hrc⟩ := hrd1 i hi
      exact .inl ⟨(hext q hq).1.reads _ (e3.reads _ hr), (hwm q hq _).2 hrc⟩
    · exact hR a h
  · rintro a ((h | h | h) | (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | h))
    · exact h.elim
    · exact h.elim
    · exact hB a (.inl h)
    · exact ⟨S, hSz, by simp [l0, Loc.add]; omega⟩
    · exact ⟨S, hSz, by simp [l1, Loc.add]; omega⟩
    · exact hB a (.inr h)

/-- `explore` after `air.simdgroup_matrix_8x8_store`. -/
theorem ex_matStore (hc : ProgOK c p) (hcap : 0 < L.cap) (hinit : InitOK init tg m0)
    (hS : ∀ k S, L.sizes.get? k = some S → S ≤ 2 ^ 63)
    {stop : Option (Nat × Nat × Nat)}
    {pa p' p'' : Path} {d d' d1 d2 dEnd : Dag} {ps : Array (Path × PEnd)}
    {ety : Ty} {as al S n : Nat} {v0 v1 : SV} {off0 off1 : Arg} {th1 : STh}
    {obls' : Array (Arg × String)} {mk : Arg → DM SV}
    (hstep : (step c pa.th).run { dag := d, obls := pa.obls } =
      .ok (.matStore ety v0 v1 (.ptr as al off0) (.ptr as al off1) th1, { dag := d', obls := obls' }))
    (hsteps : ¬ 2 * pa.th.steps > L.cap)
    (has : 0 < as) (has3 : as ≤ 3)
    (hSz : L.sizes.get? (as, al) = some S)
    (hsc : scalarOf ety = some (n, mk))
    (hm0 : (matStoreElem shared init as al S n ety v0 off0 { pa with obls := obls' }).run d' = .ok (.ok p', d1))
    (hm1 : (matStoreElem shared init as al S n ety v1 off1 p').run d1 = .ok (.ok p'', d2))
    (IH : ExOK M c p L shared tg m0 stop { p'' with th := th1 } d2 dEnd ps) :
    ExOK M c p L shared tg m0 stop pa d dEnd ps := by
  obtain ⟨hsub, hobl0⟩ := step_ext hstep
  have hS' := hS _ _ hSz
  obtain ⟨s0, e1, _, hcond1, hrd1, hrc1, hrg1, hwc1, hsem0⟩ := matStoreElem_ok (c := c) hinit hS' hsc hm0
  obtain ⟨s1, e2, _, hcond2, hrd2, hrc2, hrg2, hwc2, hsem1⟩ := matStoreElem_ok (c := c) hinit hS' hsc hm1
  have e0 : Ext pa { pa with obls := obls' } :=
    ⟨⟨#[], by simp⟩, hobl0, fun _ h => h, fun _ h => h, fun _ h => h, id⟩
  let pl : Path := { p'' with th := th1 }
  have e3 : Ext p'' pl := ⟨⟨#[], by simp [pl]⟩, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, id⟩
  have eAll : Ext pa pl := ((e0.trans e1).trans e2).trans e3
  obtain ⟨sEnd, hext, hall⟩ := IH
  refine ⟨hsub.trans (s0.trans (s1.trans sEnd)), fun q hq => ⟨eAll.trans (hext q hq).1, (hext q hq).2⟩,
    fun V mf hV => ?_⟩
  obtain ⟨cov, pw, hwm, fol⟩ := hall V mf hV
  refine ⟨fun h => cov (fun x hx => h x (by rw [show pl.conds = pa.conds from by simp [pl, hcond2, hcond1]] at hx; exact hx)),
    pw, fun q hq l => ⟨fun hl => (hwm q hq l).1 (hwc2 V mf (hV.mono sEnd) l (hwc1 V mf (hV.mono (s1.trans sEnd)) l hl)),
      fun hl => (hwm q hq l).2 (by simp only [hrc2, hrc1]; exact hl)⟩,
    fun q hq hpc hob hnf th Mm hth hmem hw hcont => ?_⟩
  have hob_pl : ∀ o ∈ pl.obls, holds V o.1 := fun o h => hob o ((hext q hq).1.obls o h)
  have hob_p'' : ∀ o ∈ p''.obls, holds V o.1 := fun o h => hob_pl o (e3.obls o h)
  have hob_p' : ∀ o ∈ p'.obls, holds V o.1 := fun o h => hob_p'' o (e2.obls o h)
  have hob_step : ∀ o ∈ obls', holds V o.1 := fun o h => hob_p' o (e1.obls o h)
  obtain ⟨⟨_, t', name, rty, vs, line, as', al', off0', off1', d0, d1', es, he, hnl, hnml, hms,
      hvs0, hleaf, hv0, hv1, hp0, hp1, _, _, _, ⟨po, hvs1, hmat, hpo0, hpo1⟩, hok⟩, hlt⟩ :=
    step_follow hc hcap hstep hsteps (s0.trans (s1.trans sEnd)) hV hob_step hth
  cases hp0; cases hp1
  have hview0 : PView { pa with obls := obls' } shared = PView pa shared := rfl
  have hw0 : WInv { pa with obls := obls' } := hw
  obtain ⟨o0, bs0, hoff0, ho0S, hbs0_pos, hbs0_sz, henc0, hsz0, hwo0, hmem1, hun0⟩ :=
    hsem0 V mf (hV.mono (s1.trans sEnd)) hob_p' (es.getD 0 default) hv0 Mm (hview0 ▸ hmem) hw0
  have hw1 : WInv p' := e1.winv hw0
  let M1 := writeN Mm ⟨as, al, o0⟩ bs0 bs0.size
  obtain ⟨o1, bs1, hoff1, ho1S, hbs1_pos, hbs1_sz, henc1, hsz1, hwo1, hmem2, hun1⟩ :=
    hsem1 V mf (hV.mono sEnd) hob_p'' (es.getD 1 default) hv1 M1 hmem1 hw1
  have hw2 : WInv pl := e3.winv (e2.winv hw1)
  have hview2 : PView pl shared = PView p'' shared := rfl
  let M2 := writeN M1 ⟨as, al, o1⟩ bs1 bs1.size
  have hpo0_eq : po + d0 = (o0 : Int) := hpo0.trans hoff0
  have hpo1_eq : po + d1' = (o1 : Int) := hpo1.trans hoff1
  have hpo0_nn : 0 ≤ po + d0 := by omega
  have hpo1_nn : 0 ≤ po + d1' := by omega
  have htoNat0 : (po + d0).toNat = o0 := by omega
  have htoNat1 : (po + d1').toNat = o1 := by omega
  let l0 : Loc := ⟨as, al, o0⟩
  let l1 : Loc := ⟨as, al, o1⟩
  let thS1 : CTh := { th with t := t', pm := th.pm, stage := .stores [(l1, bs1)] line }
  let thRes : CTh := GroupEval.resumed { th with t := t', pm := th.pm } none
  have hgoS0 : ∀ k, GroupEval.next.go (M := M) (Concrete.ops c.L c.ftz) (Concrete.codec c.L c.ftz)
      L.cap { p with yieldShared := true } (k + 1) th = .store l0 bs0 line thS1 := fun k => by
    have h := GroupLink.go_matStore (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz)
      L.cap hth.stage hth.spin hth.cap hlt he hnl hnml hms hvs0 hleaf hvs1 hmat has has3
      hpo0_nn hpo1_nn henc0 hsz0 henc1 hsz1 k
    simpa only [thS1, l0, l1, htoNat0, htoNat1] using h
  have hgoS1 : ∀ k, GroupEval.next.go (M := M) (Concrete.ops c.L c.ftz) (Concrete.codec c.L c.ftz)
      L.cap { p with yieldShared := true } (k + 1) thS1 = .store l1 bs1 line thRes := fun k =>
    GroupLink.go_stores_single (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz)
      L.cap (th := thS1) hth.spin rfl k
  have hsr0 : GroupLink.Steps (Phases.proj (kstep (nxOf M c p L.cap)))
      (⟨nxOf M c p L.cap th, 0, #[]⟩, Mm) bs0.size (⟨nxOf M c p L.cap thS1, 0, #[]⟩, M1)
      (fun a => ∃ i < bs0.size, a = l0.add i) (fun _ => False) := by
    have hnx0 : nxOf M c p L.cap th = .store l0 bs0 line thS1 := by
      unfold nxOf GroupEval.next; exact hgoS0 L.cap
    rw [hnx0]
    simpa only [M1, l0] using GroupLink.store_run (nxOf M c p L.cap) hbs0_pos l0 line thS1 Mm
  have hsr1 : GroupLink.Steps (Phases.proj (kstep (nxOf M c p L.cap)))
      (⟨nxOf M c p L.cap thS1, 0, #[]⟩, M1) bs1.size (⟨nxOf M c p L.cap thRes, 0, #[]⟩, M2)
      (fun a => ∃ i < bs1.size, a = l1.add i) (fun _ => False) := by
    have hnx1 : nxOf M c p L.cap thS1 = .store l1 bs1 line thRes := by
      unfold nxOf GroupEval.next; exact hgoS1 L.cap
    rw [hnx1]
    simpa only [M2, l1] using GroupLink.store_run (nxOf M c p L.cap) hbs1_pos l1 line thRes M1
  have hgRes : GThOK V pl.th thRes :=
    gth_resumed_none hth hok (lane_of_stop hth he (step_lane hstep))
  obtain ⟨_, k, x', M', W, R, hst, hW, hR, hB, hM, hun, hend⟩ :=
    fol q hq hpc hob hnf thRes M2 hgRes (hview2 ▸ hmem2) hw2 hcont
  have hadd0 : ∀ i, l0.add i = ⟨as, al, o0 + i⟩ := fun i => by simp [l0, Loc.add]
  have hadd1 : ∀ i, l1.add i = ⟨as, al, o1 + i⟩ := fun i => by simp [l1, Loc.add]
  refine ⟨fun f hf => ?_, bs0.size + (bs1.size + k), x', M',
    fun a => (∃ i < bs0.size, a = l0.add i) ∨ ((∃ i < bs1.size, a = l1.add i) ∨ W a),
    fun a => False ∨ (False ∨ R a),
    GroupLink.Steps.trans _ hsr0 (GroupLink.Steps.trans _ hsr1 hst),
    ?_, ?_, ?_, hM, ?_, hend⟩
  · cases f with
    | zero => omega
    | succ f' =>
      dsimp only [yprog]
      rw [hgoS0 f']
      unfold nxOf GroupEval.next
      exact (hgoS0 L.cap).symm
  · rintro a (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | h)
    · rw [hadd0]
      obtain ⟨hwo', hwc'⟩ := hwo0 i (by omega)
      exact ⟨(hext q hq).1.worder _ (e3.worder _ (e2.worder _ hwo')),
        (hwm q hq _).1 (hwc2 V mf (hV.mono sEnd) _ hwc')⟩
    · rw [hadd1]
      obtain ⟨hwo', hwc'⟩ := hwo1 i (by omega)
      exact ⟨(hext q hq).1.worder _ (e3.worder _ hwo'), (hwm q hq _).1 hwc'⟩
    · exact hW a h
  · rintro a (h | h | h)
    · exact h.elim
    · exact h.elim
    · exact hR a h
  · rintro a ((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | h) | (h | h | h))
    · exact ⟨S, hSz, by simp [l0, Loc.add]; omega⟩
    · exact ⟨S, hSz, by simp [l1, Loc.add]; omega⟩
    · exact hB a (.inl h)
    · exact h.elim
    · exact h.elim
    · exact hB a (.inr h)
  · intro a ha
    have ha_p'' : a ∉ p''.worder := fun h => ha ((hext q hq).1.worder _ (e3.worder _ h))
    have ha_p' : a ∉ p'.worder := fun h => ha_p'' (e2.worder _ h)
    rw [hun a ha]
    exact (hun1 a ha_p'').trans (hun0 a ha_p')

end Matrix

end AIRLean.Prove
