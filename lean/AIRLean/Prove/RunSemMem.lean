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
    cases hget : wc.get? (sloc as al (j * n) i) with
    | some prev =>
      rw [show wc.get? { space := as, alloc := al, off := j * n + i } = some prev from hget] at h
      obtain ⟨nc, d3, h3, hp⟩ := DM.bind_ok h; obtain ⟨rfl, rfl⟩ := DM.pure_ok hp
      obtain ⟨s3, v3⟩ := or1_val (DM.dm_ok h3)
      exact ⟨nc, rfl, s3, fun V mf hc => by rw [v3 V m0 mf hc, getD_of_get? hget]⟩
    | none =>
      rw [show wc.get? { space := as, alloc := al, off := j * n + i } = none from hget] at h
      obtain ⟨nc, d3, h3, hp⟩ := DM.bind_ok h; obtain ⟨rfl, rfl⟩ := DM.pure_ok h3; obtain ⟨rfl, rfl⟩ := DM.pure_ok hp
      exact ⟨nc, rfl, Dag.Sub.refl _, fun V _ _ => by rw [getD_of_get?_none hget]; simp [not_holds_imm0 V]⟩
  obtain ⟨nc, rfl, s3, v3⟩ := hnc
  have s13 : d.Sub d' := s1.trans (s2.trans s3)
  have hl_eq : ({ space := as, alloc := al, off := j * n + i } : Loc) = sloc as al (j * n) i := rfl
  rw [hl_eq] at v1
  obtain ⟨hp1, hp2, hp3⟩ := hp
  refine ⟨s13, fun l hl => by split; exact hp1 l hl; exact Array.mem_push_of_mem _ (hp1 l hl),
    fun hwinv => ?_, fun V mf hc => ?_⟩
  · obtain ⟨ha, hb⟩ := hp2 hwinv
    refine ⟨fun j' i' hd => ?_, fun l => ?_⟩
    · rcases hd with hd | ⟨rfl, rfl⟩
      · split; exact ha j' i' hd; exact Array.mem_push_of_mem _ (ha j' i' hd)
      · split; exact (hb _).mpr ‹_›; exact Array.mem_push_self
    · rw [Std.HashMap.contains_insert]; split
      · rename_i hc'; rw [hb l]; by_cases e : sloc as al (j * n) i = l <;> simp_all
      · rw [Array.mem_push, hb l]; by_cases e : sloc as al (j * n) i = l <;> simp_all [Ne.symm]
  · have hc0 := hc.mono s13; have hc1 := hc.mono (s2.trans s3); have hc2 := hc.mono s3
    obtain ⟨hwm, hsel⟩ := hp3 V mf hc0
    have hhjV : holds V hj ↔ Hit V j := hhj V mf hc0
    refine ⟨fun l hl => ?_, fun j0 hj0 hhit0 huniq => ?_⟩
    · by_cases el : l = sloc as al (j * n) i
      · subst el; rw [getD_insert_self]; exact (v3 V mf hc).mpr (.inl (hwm _ hl))
      · rw [getD_insert_ne _ _ _ (Ne.symm el)]; exact hwm l hl
    · obtain ⟨hwc0, hmem0⟩ := hsel j0 hj0 hhit0 huniq
      refine ⟨fun i' hi' hd => ?_, fun Mm hm => ?_⟩
      · rcases hd with hd | ⟨rfl, rfl⟩
        · by_cases el : sloc as al (j0 * n) i' = sloc as al (j * n) i
          · rw [el, getD_insert_self]; exact (v3 V mf hc).mpr (.inl (el ▸ hwc0 i' hi' hd))
          · rw [getD_insert_ne _ _ _ (Ne.symm el)]; exact hwc0 i' hi' hd
        · rw [getD_insert_self]; exact (v3 V mf hc).mpr (.inr (hhjV.mpr hhit0))
      · obtain ⟨hmHit, hmOff⟩ := hmem0 Mm hm
        refine ⟨fun i' hi' hd => ?_, fun l hl => ?_⟩
        · rcases hd with hd | ⟨rfl, rfl⟩
          · obtain ⟨a, ha, hv⟩ := hmHit i' hi' hd
            have hne : sloc as al (j * n) i ≠ sloc as al (j0 * n) i' := fun e => by
              obtain ⟨rfl, rfl⟩ := sloc_mul_inj hilt hi' e; exact hfresh j i hd hj0 hi' ⟨rfl, rfl⟩
            exact ⟨a, by rw [ProofUtil.hashMap_get?_insert_ne _ _ hne]; exact ha, hv⟩
          · refine ⟨nv, ProofUtil.hashMap_get?_insert_self .., ?_⟩
            have htrue : (hj.val V 1).getLsbD 0 = true := hhjV.mpr hhit0
            rw [v2 V m0 mf hc2, htrue]; simp
        · by_cases el : l = sloc as al (j * n) i
          · subst el
            have hneJ : j ≠ j0 := fun e => by subst e; exact hl i hilt (.inr ⟨rfl, rfl⟩) rfl
            have hfalse : (hj.val V 1).getLsbD 0 = false := by
              have : ¬ holds V hj := fun h => huniq j hjlt hneJ (hhjV.mp h); simpa [holds] using this
            simp only [HOrElse.hOrElse, OrElse.orElse, Option.orElse, ProofUtil.hashMap_get?_insert_self]
            rw [v2 V m0 mf hc2, hfalse]; simp only [Bool.cond_false]
            exact v1 V mf hc1 Mm hm
          · rw [ProofUtil.hashMap_get?_insert_ne _ _ (Ne.symm el)]
            exact hmOff l fun i' hi' hd => hl i' hi' (.inl hd)

private theorem scInv_congr_done {pa : Path} {bs : Array Arg} {as al n cnt : Nat}
    {Hit : (Nat → PBV) → Nat → Prop} {d1 d2 : Nat → Nat → Prop}
    {st : Std.HashMap Loc Arg × Array Loc × Std.HashMap Loc Arg} {d : Dag}
    (heq : ∀ j i, d1 j i ↔ d2 j i)
    (hp : ScInv m0 tg shared pa bs as al n cnt Hit d1 st d) :
    ScInv m0 tg shared pa bs as al n cnt Hit d2 st d := by
  have heq' : d1 = d2 := funext fun j => funext fun i => propext (heq j i)
  exact heq' ▸ hp

theorem scatterStore_ok (hinit : InitOK init tg m0) {pa : Path} {bs : Array Arg}
    {as al n cnt : Nat} {hitOf : Nat → DM Arg} (Hit : (Nat → PBV) → Nat → Prop)
    {d d' : Dag} {w : Std.HashMap Loc Arg} {wo : Array Loc} {wc : Std.HashMap Loc Arg}
    (hh : ∀ j d a d', (hitOf j).run d = .ok (a, d') → d.Sub d' ∧
      ∀ V m0 mf, d'.Cons V m0 mf → (holds V a ↔ Hit V j))
    (hs : (scatterStore shared init pa bs as al n cnt hitOf).run d = .ok ((w, wo, wc), d')) :
    d.Sub d' ∧
    ScInv m0 tg shared pa bs as al n cnt Hit (fun j i => j < cnt ∧ i < n) (w, wo, wc) d' := by
  unfold scatterStore at hs
  refine DM.foldlM_range_ok (b := (pa.writes, pa.worder, pa.wcond))
    (fun k st d1 => ScInv m0 tg shared pa bs as al n cnt Hit (fun j i => j < k ∧ i < n) st d1)
    ⟨fun _ h => h, fun hw => ⟨fun _ _ hd => by omega, hw⟩,
      fun _ _ _ => ⟨fun _ h => h, fun _ _ _ _ => ⟨fun _ _ hd => by omega, fun _ hm =>
        ⟨fun _ _ hd => by omega, fun l _ => hm l⟩⟩⟩⟩
    (fun k hk st0 d0 st1 d1 hinv0 e => by
      obtain ⟨hj, dJ, hhit, hbytes⟩ := DM.bind_ok e
      obtain ⟨sJ, vJ⟩ := hh k d0 hj dJ hhit
      obtain ⟨sB, hinvB⟩ := DM.foldlM_range_ok (b := st0)
        (fun m stB dB => dJ.Sub dB ∧ ScInv m0 tg shared pa bs as al n cnt Hit
          (fun j i => (j < k ∧ i < n) ∨ (j = k ∧ i < m)) stB dB)
        ⟨Dag.Sub.refl _, scInv_congr_done (fun j i => by omega) (scInv_mono hinv0 sJ)⟩
        (fun m hm stM dM stB dB ⟨sM, hinvM⟩ eb => by
          obtain ⟨sB, hinvB⟩ := scatterByte_ok hinit hk hm
            (fun V mf hc => vJ V m0 mf (hc.mono sM))
            (fun j' i' hd _ _ => by rcases hd with ⟨h1, _⟩ | ⟨_, h2⟩ <;> omega) hinvM eb
          exact ⟨sB, sM.trans sB, scInv_congr_done (fun j i => by omega) hinvB⟩) hbytes
      exact ⟨sJ.trans sB, scInv_congr_done (fun j i => by omega) hinvB.2⟩) hs

/-- Package `scatterStore_ok` + `selOf_ok` + encoding into the post-condition of `ex_store_gen` / `sharedStoreBytes_ok`. -/
private theorem scatterStore_mem_ok (hinit : InitOK init tg m0)
    {pa : Path} {d2 d3 d4 : Dag} {ty : Ty} {v : SV} {offA : Arg} {more : Array (Arg × String)}
    {as al n S : Nat} {bs : Array Arg} {hitOf : Nat → DM Arg}
    {w : Std.HashMap Loc Arg} {wo : Array Loc} {wc : Std.HashMap Loc Arg}
    (Hit : (Nat → PBV) → Nat → Prop)
    (hs3 : d2.Sub d3)
    (venc : ∀ V mf, d2.Cons V m0 mf → ∀ xv, SVOK V v xv →
      0 < n ∧ ∃ bsC, (Concrete.codec c.L c.ftz).enc ty xv = .ok bsC ∧ bsC.size = n ∧
        bsC.size ≤ (Concrete.codec c.L c.ftz).size ty ∧
        ∀ i < n, (bsC.data[i]!).toNat = (bs[i]!.val V 8).toNat)
    (hh : ∀ j d a d', (hitOf j).run d = .ok (a, d') → d.Sub d' ∧
      ∀ V m0 mf, d'.Cons V m0 mf → (holds V a ↔ Hit V j))
    (hsel : ∀ V mf, d3.Cons V m0 mf → (∀ o ∈ more, holds V o.1) →
      ∃ j0 < S / n, Hit V j0 ∧ (∀ j < S / n, j ≠ j0 → ¬ Hit V j) ∧
        (offA.val V 64).toInt = ((j0 * n : Nat) : Int))
    (hscat : (scatterStore shared init pa bs as al n (S / n) hitOf).run d3 = .ok ((w, wo, wc), d4)) :
    let ps0 : Path := { pa with obls := pa.obls ++ more, writes := w, worder := wo, wcond := wc }
    d3.Sub d4 ∧ Ext pa ps0 ∧
    (∀ V mf, d4.Cons V m0 mf → ∀ l, holds V (pa.wcond.getD l (.imm 0)) → holds V (ps0.wcond.getD l (.imm 0))) ∧
    ∀ V mf, d4.Cons V m0 mf → (∀ o ∈ ps0.obls, holds V o.1) →
      ∀ xv, SVOK V v xv → ∀ Mm, MemOK V m0 tg (PView pa shared) Mm → WInv pa →
        ∃ (o0 : Nat) (bsC : ByteArray), (offA.val V 64).toInt = (o0 : Int) ∧ o0 + n ≤ S ∧
          0 < bsC.size ∧ bsC.size = n ∧
          (Concrete.codec c.L c.ftz).enc ty xv = .ok bsC ∧
          bsC.size ≤ (Concrete.codec c.L c.ftz).size ty ∧
          (∀ i < n, ({ space := as, alloc := al, off := o0 + i } : Loc) ∈ ps0.worder ∧
            holds V (ps0.wcond.getD ⟨as, al, o0 + i⟩ (.imm 0))) ∧
          MemOK V m0 tg (PView ps0 shared) (writeN Mm ⟨as, al, o0⟩ bsC bsC.size) ∧
          (∀ a, a ∉ ps0.worder → writeN Mm ⟨as, al, o0⟩ bsC bsC.size a = Mm a) := by
  obtain ⟨s4, hsc1, hsc2, hsc3⟩ := scatterStore_ok hinit Hit hh hscat
  refine ⟨s4, ⟨⟨#[], by simp⟩, fun o h => Array.mem_append.mpr (.inl h), hsc1, fun _ h => h,
      fun _ h => h, fun hw => (hsc2 hw).2⟩, fun V mf hV => (hsc3 V mf hV).1,
    fun V mf hV hob xv hxv Mm hmem hw => ?_⟩
  obtain ⟨j0, hj0, hhit0, huniq, hoff⟩ := hsel V mf (hV.mono s4)
    (fun o h => hob o (Array.mem_append.mpr (.inr h)))
  obtain ⟨hn0, bsC, henc, hsize, hsz, hbyte⟩ := venc V mf (hV.mono (hs3.trans s4)) xv hxv
  obtain ⟨hwc_j0, hmem_j0⟩ := (hsc3 V mf hV).2 j0 hj0 hhit0 huniq
  obtain ⟨hmHit, hmOff⟩ := hmem_j0 Mm hmem
  have hadd_eq : ∀ i, (⟨as, al, j0 * n⟩ : Loc).add i = sloc as al (j0 * n) i := fun _ => rfl
  refine ⟨j0 * n, bsC, hoff, div_mul_succ_le hj0, by omega, hsize, henc, hsz,
    fun i hi => ⟨(hsc2 hw).1 j0 i ⟨hj0, hi⟩, hwc_j0 i hi ⟨hj0, hi⟩⟩, ?_, ?_⟩
  · intro a
    by_cases ha : ∃ i < n, a = sloc as al (j0 * n) i
    · obtain ⟨i, hi, rfl⟩ := ha
      obtain ⟨b, hb, hbv⟩ := hmHit i hi ⟨hj0, hi⟩
      have hpv : PView { pa with obls := pa.obls ++ more, writes := w, worder := wo, wcond := wc } shared
          (sloc as al (j0 * n) i) = some b := by simp only [PView]; rw [hb]; rfl
      rw [hpv]; simp only
      rw [← hadd_eq, GroupLink.writeN_at _ _ _ (by omega), hbyte i hi, hbv]
    · have hne : ∀ i < n, a ≠ sloc as al (j0 * n) i := fun i hi e => ha ⟨i, hi, e⟩
      rw [GroupLink.writeN_off _ _ _ fun i hi e => hne i (by omega) (e.trans (hadd_eq i))]
      exact hmOff a fun i hi _ => hne i hi
  · intro a ha; rw [GroupLink.writeN_off]
    intro i hi e; exact ha (e ▸ (hadd_eq i ▸ (hsc2 hw).1 j0 i ⟨hj0, by omega⟩))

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
    (has : 0 < as) (has3 : as ≤ 3) (hSz : L.sizes.get? (as, al) = some S) (_hSn : ¬ S < n)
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
  obtain ⟨hbsz, s2, vbs⟩ := bytesOf_val hbs
  obtain ⟨s4, eS, hwc, hsem⟩ := scatterStore_mem_ok (c := c) hinit Hit hs3
    (fun V mf hV xv hxv => store_enc c.L c.ftz hty hbsz (fun i hi => vbs V m0 mf hV i hi) hxv)
    hh hsel hscat
  exact ex_store_gen hc hcap hstep hsteps has has3 hSz (s2.trans (hs3.trans s4)) eS rfl rfl hwc hsem IH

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
    refine ⟨fun i hi => ?_, fun j hj => by rw [getD_insert_ne _ _ _ (by omega)]; exact hout j (by omega)⟩
    by_cases hin' : i = n
    · subst hin'; exact getD_insert_self ..
    · rw [getD_insert_ne _ _ _ (by omega)]; exact hin i (by omega)

theorem priv_foldl_init (s : Std.HashSet Nat) (o : Nat) :
    ∀ n j,
      j ∈ (List.range n).foldl (fun (acc : Std.HashSet Nat) i => acc.insert (o + i)) s →
      (j < o ∨ o + n ≤ j) → j ∈ s
  | 0, _, h, _ => h
  | n + 1, j, h, hord => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Std.HashSet.mem_insert] at h
    rcases h with heq | hprev
    · exfalso; have := eq_of_beq heq; omega
    · exact priv_foldl_init s o n j hprev (by omega)

theorem priv_init_all_of_all {init : Std.HashSet Nat} {o n : Nat}
    (h : ¬ (!(List.range n).all (fun i => init.contains (o + i))) = true) :
    ∀ i < n, o + i ∈ init := by
  have hall : (List.range n).all (fun i => init.contains (o + i)) = true := by simpa using h
  rw [List.all_eq_true] at hall
  exact fun i hi => Std.HashSet.contains_iff_mem.mp (hall i (List.mem_range.mpr hi))

theorem privInitObls_ok {init : Std.HashSet Nat} {n cnt : Nat} {hitOf : Nat → DM Arg}
    (Hit : (Nat → PBV) → Nat → Prop) {d d' : Dag} {obls : Array (Arg × String)}
    (hh : ∀ j d a d', (hitOf j).run d = .ok (a, d') → d.Sub d' ∧
      ∀ V m0 mf, d'.Cons V m0 mf → (holds V a ↔ Hit V j))
    (ho : (privInitObls init n cnt hitOf).run d = .ok (obls, d')) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf → (∀ o ∈ obls, holds V o.1) →
      ∀ j < cnt, Hit V j → ∀ i < n, j * n + i ∈ init := by
  unfold privInitObls at ho
  exact DM.foldlM_range_ok
    (fun k acc d1 => ∀ V m0 mf, d1.Cons V m0 mf → (∀ o ∈ acc, holds V o.1) →
      ∀ j < k, Hit V j → ∀ i < n, j * n + i ∈ init)
    (fun _ _ _ _ _ j hj => absurd hj (Nat.not_lt_zero _))
    (fun k _ acc0 d0 acc1 d1 v0 h1 => by
      by_cases hall : (List.range n).all (fun i => init.contains (k * n + i)) = true
      · simp only [hall, ↓reduceIte] at h1; obtain ⟨rfl, rfl⟩ := DM.pure_ok h1
        refine ⟨Dag.Sub.refl _, fun V m0 mf hc hob j hj hhit i hi => ?_⟩
        by_cases hjk : j = k
        · subst hjk; rw [List.all_eq_true] at hall
          exact Std.HashSet.contains_iff_mem.mp (hall i (List.mem_range.mpr hi))
        · exact v0 V m0 mf hc hob j (by omega) hhit i hi
      · simp only [hall] at h1
        obtain ⟨hj, dH, hhitM, hrest2⟩ := DM.bind_ok h1
        obtain ⟨nh, dN, hnot, hpure⟩ := DM.bind_ok hrest2
        obtain ⟨rfl, rfl⟩ := DM.pure_ok hpure
        obtain ⟨sH, vH⟩ := hh k d0 hj dH hhitM
        obtain ⟨sN, vN⟩ := not1_val (DM.dm_ok hnot)
        refine ⟨sH.trans sN, fun V m0 mf hc hob j hjlt hhit i hi => ?_⟩
        by_cases hjk : j = k
        · subst hjk; exfalso
          exact ((vN V m0 mf hc).mp (hob _ Array.mem_push_self)) ((vH V m0 mf (hc.mono sN)).mpr hhit)
        · exact v0 V m0 mf (hc.mono (sH.trans sN)) (fun o ho => hob o (Array.mem_push.mpr (.inl ho)))
            j (by omega) hhit i hi) ho

private theorem priv_load_bytes_leNat (V : Nat → PBV) (sa : SAlloc) (o m : Nat) (acc : Arg)
    (hacc : (acc.val V (8 * m)).toNat = leL ((List.range m).map fun i => ((sa.bytes.getD (o + i) (.imm 0)).val V 8).toNat)) :
    ∃ bs : Array UInt8, bs.size = m ∧
      (∀ i < m, (bs[i]!).toNat = ((sa.bytes.getD (o + i) (.imm 0)).val V 8).toNat) ∧
      GroupLink.leNat ⟨bs⟩ = (acc.val V (8 * m)).toNat := by
  let bs : Array UInt8 := ((List.range m).map fun i => UInt8.ofNat ((sa.bytes.getD (o + i) (.imm 0)).val V 8).toNat).toArray
  refine ⟨bs, by simp [bs], fun i hi => ?_, ?_⟩
  · rw [getElem!_pos bs i (by simp [bs, hi])]
    simp only [bs, List.getElem_toArray, List.getElem_map, List.getElem_range]
    exact Nat.mod_eq_of_lt (BitVec.isLt _)
  · rw [hacc, leNat_of_fn]; congr 1
    apply List.ext_getElem (by simp)
    intro i _ _; simp only [List.getElem_map, List.getElem_range]; exact Nat.mod_eq_of_lt (BitVec.isLt _)

theorem priv_load_scalar (L : Layout) (ftz : Bool) {ty : Ty} {n : Nat} {mk : Arg → DM SV}
    (hsc : scalarOf ty = some (n, mk)) {acc : Arg} {d d' : Dag} {sv : SV}
    (hmk : (mk acc).run d = .ok (sv, d')) :
    0 < n ∧ d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf →
      ∀ {sp : SPriv} {pm : Concrete.Priv} (_hp : PrivOK V sp pm) {al o : Nat}
        (hlo : sp.base ≤ al) (hhi : al < sp.base + sp.allocs.size)
        (_hlv : (sp.allocs[al - sp.base]'(by omega)).live = true)
        (_hb : o + n ≤ (sp.allocs[al - sp.base]'(by omega)).size)
        (_hinit : ∀ i < n, o + i ∈ (sp.allocs[al - sp.base]'(by omega)).init),
        (acc.val V (8 * n)).toNat = leL ((List.range n).map fun i =>
          (((sp.allocs[al - sp.base]'(by omega)).bytes.getD (o + i) (.imm 0)).val V 8).toNat) →
        ∃ v, (Concrete.ops L ftz).load pm ty (.ptr 0 ⟨al, (o : Int)⟩) none = .ok v ∧ SVOK V sv v := by
  unfold scalarOf at hsc
  split at hsc
  · rename_i w; split at hsc; rotate_left; · cases hsc
    rename_i hokw; simp only [okW, Bool.and_eq_true, decide_eq_true_eq] at hokw
    simp only [Option.some.injEq, Prod.mk.injEq] at hsc; obtain ⟨rfl, rfl⟩ := hsc
    obtain ⟨r, d1, h1, h2⟩ := DM.bind_ok hmk; obtain ⟨rfl, rfl⟩ := DM.pure_ok h2
    obtain ⟨s, v⟩ := extract_val (DM.dm_ok h1)
    refine ⟨by omega, s, fun V m0 mf hc sp pm hp al o hlo hhi hlv hb hinit hacc => ?_⟩
    obtain ⟨bs, hbs_sz, hbs_at, hle⟩ := priv_load_bytes_leNat V (sp.allocs[al - sp.base]'(by omega)) o _ acc hacc
    refine ⟨_, priv_load_int hp L ftz hokw.2 hlo hhi hlv hb hinit hbs_sz hbs_at, ?_⟩
    show Val.int w _ = Val.int w (Int.u64 (r.val V w))
    congr 1; rw [hle, Int.u64, v V m0 mf hc]; simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
  · rename_i k; split at hsc; · cases hsc
    simp only [Option.some.injEq, Prod.mk.injEq] at hsc; obtain ⟨rfl, rfl⟩ := hsc
    obtain ⟨rfl, rfl⟩ := DM.pure_ok hmk
    have hk8 : 8 * (k.bits / 8) = k.bits := by cases k <;> rfl
    refine ⟨by cases k <;> decide, Dag.Sub.refl _, fun V _ _ _ sp pm hp al o hlo hhi hlv hb hinit hacc => ?_⟩
    obtain ⟨bs, hbs_sz, hbs_at, hle⟩ := priv_load_bytes_leNat V (sp.allocs[al - sp.base]'(by omega)) o _ acc hacc
    refine ⟨_, priv_load_flt hp L ftz hlo hhi hlv hb hinit hbs_sz hbs_at, ?_⟩
    show Val.flt k _ = Val.flt k (Int.u64 (acc.val V k.bits))
    rw [hk8] at hle; rw [hle]; rfl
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
  rcases hty with ⟨w, rfl, rfl, rfl, _, hw64, rfl⟩ | ⟨k, rfl, rfl, rfl, _, rfl⟩
  · have hxv' : xv = .int aw (Int.u64 (x.val V aw)) := hxv; subst hxv'
    have hu := u64_toNat hw64 (x.val V aw)
    exact priv_store_int hp L ftz hw64 (hu ▸ BitVec.isLt _) hlo hhi hlv hb
      (fun i hi => by rw [hin i hi, hu, hsh]) hout hinit_out
  · have hxv' : xv = .flt k (Int.u64 (x.val V k.bits)) := hxv; subst hxv'
    have hu := u64_toNat (ProofUtil.fkind_bits_le k) (x.val V k.bits)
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
  unfold privScatterStore at hs
  obtain ⟨s, v⟩ := DM.foldlM_range_ok (b := bytes)
    (fun k (m : Std.HashMap Nat Arg) d1 => ∀ V mf, d1.Cons V m0 mf →
      ∀ j0 < cnt, Hit V j0 → (∀ j < cnt, j ≠ j0 → ¬ Hit V j) →
        (j0 < k → ∀ i < n, ((m.getD (j0 * n + i) (.imm 0)).val V 8).toNat = (bs[i]!.val V 8).toNat) ∧
        (∀ o, (j0 < k → o < j0 * n ∨ j0 * n + n ≤ o) →
          ((m.getD o (.imm 0)).val V 8).toNat = ((bytes.getD o (.imm 0)).val V 8).toNat))
    (fun _ _ _ _ _ _ _ => ⟨fun h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩)
    (fun k hk m0' d0 m1 d1 v0 e => by
      obtain ⟨hj, dJ, hhit, hbytes⟩ := DM.bind_ok e
      obtain ⟨sJ, vJ⟩ := hh k d0 hj dJ hhit
      obtain ⟨sB, _, vB⟩ := DM.foldlM_range_ok (b := m0')
        (fun r (mB : Std.HashMap Nat Arg) dB => dJ.Sub dB ∧ ∀ V mf, dB.Cons V m0 mf →
          ∀ j0 < cnt, Hit V j0 → (∀ j < cnt, j ≠ j0 → ¬ Hit V j) →
            (∀ i < r, j0 = k → ((mB.getD (k * n + i) (.imm 0)).val V 8).toNat = (bs[i]!.val V 8).toNat) ∧
            (∀ o, (j0 = k → o < k * n ∨ k * n + r ≤ o) →
              ((mB.getD o (.imm 0)).val V 8).toNat = ((m0'.getD o (.imm 0)).val V 8).toNat))
        ⟨Dag.Sub.refl _, fun _ _ _ _ _ _ _ => ⟨fun _ hi => absurd hi (Nat.not_lt_zero _), fun _ _ => rfl⟩⟩
        (fun r hr mR dR mB dB ⟨sR, vR⟩ eb => by
          obtain ⟨nv, dN, hite, hpure⟩ := DM.bind_ok eb; obtain ⟨rfl, rfl⟩ := DM.pure_ok hpure
          obtain ⟨sN, vN⟩ := ite_val (DM.dm_ok hite)
          refine ⟨sN, sR.trans sN, fun V mf hc j0 hj0 hhit0 huniq => ?_⟩
          obtain ⟨hinR, houtR⟩ := vR V mf (hc.mono sN) j0 hj0 hhit0 huniq
          have hhjV : holds V hj ↔ Hit V k := vJ V m0 mf (hc.mono (sR.trans sN))
          refine ⟨fun i hi heq => ?_, fun o ho => ?_⟩
          · subst heq; by_cases hir : i = r
            · subst hir; rw [getD_insert_self, vN V m0 mf hc]
              have ht : (hj.val V 1).getLsbD 0 = true := hhjV.mpr hhit0; simp [ht]
            · rw [getD_insert_ne _ _ _ (by omega)]; exact hinR i (by omega) rfl
          · by_cases hoeq : o = k * n + r
            · subst hoeq
              have hne : k ≠ j0 := fun e => by have := ho e.symm; omega
              have hf : (hj.val V 1).getLsbD 0 = false := by
                have : ¬ holds V hj := fun h => huniq k hk hne (hhjV.mp h); simpa [holds] using this
              rw [getD_insert_self, vN V m0 mf hc, hf]; simp only [Bool.cond_false]
              exact houtR (k * n + r) (fun e => absurd e.symm hne)
            · rw [getD_insert_ne _ _ _ (Ne.symm hoeq)]; exact houtR o (fun e => by have := ho e; omega)) hbytes
      refine ⟨sJ.trans sB, fun V mf hc j0 hj0 hhit0 huniq => ?_⟩
      obtain ⟨hin0, hout0⟩ := v0 V mf (hc.mono (sJ.trans sB)) j0 hj0 hhit0 huniq
      obtain ⟨hinB, houtB⟩ := vB V mf hc j0 hj0 hhit0 huniq
      refine ⟨fun hj0k i hi => ?_, fun o ho => ?_⟩
      · by_cases heq : j0 = k
        · subst heq; exact hinB i hi rfl
        · rw [houtB (j0 * n + i) (fun e => absurd e heq)]; exact hin0 (by omega) i hi
      · by_cases heq : j0 = k
        · subst heq; rw [houtB o (fun _ => ho (by omega))]; exact hout0 o (fun _ => by omega)
        · rw [houtB o (fun e => absurd e heq)]; exact hout0 o (fun _ => ho (by omega))) hs
  exact ⟨s, fun V mf hc j0 hj0 hhit0 huniq =>
    let r := v V mf hc j0 hj0 hhit0 huniq; ⟨r.1 hj0, fun o ho => r.2 o (fun _ => ho)⟩⟩

/-- Shared `ExOK` lifting combinator for private-memory steps producing `.next t' pm' ()`. -/
private theorem ex_next_priv (hc : ProgOK c p) (hcap : 0 < L.cap)
    {pa pl : Path} {d d' dB d1 : Dag} {ps : Array (Path × PEnd)} {o : SOut}
    {obls' : Array (Arg × String)}
    (hstep : (step c pa.th).run { dag := d, obls := pa.obls } = .ok (o, { dag := d', obls := obls' }))
    (hsteps : ¬ 2 * pa.th.steps > L.cap)
    (hdB : d'.Sub dB)
    (hcond : pl.conds = pa.conds) (hobl : ∀ o ∈ obls', o ∈ pl.obls)
    (hwr : pl.writes = pa.writes) (hwo : pl.worder = pa.worder)
    (hwc : pl.wcond = pa.wcond) (hrc : pl.rcond = pa.rcond)
    (hrd : ∀ l ∈ pa.reads, l ∈ pl.reads) (hrg : ∀ r ∈ pa.regions, r ∈ pl.regions)
    (IH : ExOK M c p L shared tg m0 stop pl dB d1 ps)
    (hnext : ∀ V mf, d1.Cons V m0 mf → (∀ o ∈ pl.obls, holds V o.1) →
      ∀ th : CTh, GThOK V pa.th th →
        StepSim V c th.pm o (Eval.step (Concrete.ops c.L c.ftz) (yprog p) GroupEval.noHook th.t th.pm ()) →
        ∃ t' pm', Eval.step (Concrete.ops c.L c.ftz) (yprog p) GroupEval.noHook th.t th.pm () = .next t' pm' () ∧
          ThOK V pl.th t' pm' ∧ pl.th.lane = pa.th.lane) :
    ExOK M c p L shared tg m0 stop pa d d1 ps := by
  obtain ⟨hsub, hobl0⟩ := step_ext hstep
  have hview : PView pl shared = PView pa shared := by funext l; simp [PView, hwr]
  have e0 : Ext pa pl := Ext.of_same_writes hcond (fun o h => hobl o (hobl0 o h)) hwr hwo hrd hrg
  obtain ⟨s1, hext, hall⟩ := IH
  refine ⟨hsub.trans (hdB.trans s1), fun q hq => ⟨e0.trans (hext q hq).1, (hext q hq).2⟩, fun V mf hV => ?_⟩
  obtain ⟨cov, pw, hwm, fol⟩ := hall V mf hV
  refine ⟨fun h => cov (fun x hx => h x (hcond ▸ hx)), pw,
    fun q hq l => ⟨fun hl => (hwm q hq l).1 (hwc.symm ▸ hl), fun hl => (hwm q hq l).2 (hrc.symm ▸ hl)⟩,
    fun q hq hpc hob hnf th Mm hth' hmem hw hcont => ?_⟩
  have hobq : ∀ o ∈ pl.obls, holds V o.1 := fun o h => hob o ((hext q hq).1.obls o h)
  obtain ⟨hss, hlt⟩ := step_follow hc hcap hstep hsteps (hdB.trans s1) hV (fun y hy => hobq y (hobl y hy)) hth'
  obtain ⟨t', pm', he, hok, hlane⟩ := hnext V mf hV hobq th hth' hss
  have hg2 : GThOK V pl.th { th with t := t', pm := pm' } :=
    ⟨hok, hth'.stage, hth'.spin, hth'.cap, lane_of_next hth' he hlane⟩
  have hw2 : WInv pl := by unfold WInv; rw [hwo, hwr]; exact hw
  obtain ⟨hgo', hres⟩ := fol q hq hpc hob hnf { th with t := t', pm := pm' } Mm hg2 (hview ▸ hmem) hw2 hcont
  obtain ⟨hgo, hn⟩ := go_of_next hth'.stage hth'.spin hth'.cap hlt he hgo'
  exact ⟨hgo, by rw [hn]; exact hres⟩

/-- Unified `privLoadElem` error preservation (`d = d'`). -/
theorem privLoadElem_err {a : SAlloc} {n : Nat} {decC : Array Arg → DM SV}
    {decS : (Nat → DM Arg) → Nat → DM SV} {off : Arg} {pa : Path} {why : String} {d d' : Dag}
    (h : (privLoadElem a n decC decS off pa).run d = .ok (.error why, d')) : d = d' := by
  unfold privLoadElem at h; cases off <;> dsimp only at h
  all_goals
    repeat (split at h; · exact (DM.pure_ok h).2.symm)
    try (split at h; · exact (DM.throw_ok h).elim)
    repeat (obtain ⟨_, _, _, h⟩ := DM.bind_ok h)
    cases (DM.pure_ok h).1

/-- Unified `privStoreBytes` error preservation (`d = d'`). -/
theorem privStoreBytes_err {priv : SPriv} {al n : Nat} {mkBytes : DM (Array Arg)}
    {off : Arg} {pa : Path} {why : String} {d d' : Dag}
    (h : (privStoreBytes priv al n mkBytes off pa).run d = .ok (.error why, d')) : d = d' := by
  unfold privStoreBytes at h; cases off <;> dsimp only at h
  all_goals
    repeat (split at h; · exact (DM.pure_ok h).2.symm)
    try (split at h; · exact (DM.throw_ok h).elim)
    repeat (obtain ⟨_, _, _, h⟩ := DM.bind_ok h)
    cases (DM.pure_ok h).1

/-- Unified soundness for `privLoadElem` (constant or symbolic offset, scalar or composite). -/
theorem privLoadElem_ok {sp : SPriv} {ty : Ty} {al n : Nat}
    {decC : Array Arg → DM SV} {decS : (Nat → DM Arg) → Nat → DM SV}
    {off : Arg} {pa pl : Path} {sv : SV} {d d' : Dag}
    (hlo : sp.base ≤ al) (hhi : al < sp.base + sp.allocs.size)
    (hlv : (sp.allocs[al - sp.base]'(by omega)).live = true) (hn0 : 0 < n)
    (hdecC : ∀ (bs : Array Arg) d0 sv0 d1, bs.size = n → (decC bs).run d0 = .ok (sv0, d1) →
      d0.Sub d1 ∧ ∀ V m0 mf, d1.Cons V m0 mf → ∀ pm, PrivOK V sp pm →
        ∀ o, o + n ≤ (sp.allocs[al - sp.base]'(by omega)).size →
          (∀ i < n, o + i ∈ (sp.allocs[al - sp.base]'(by omega)).init) →
          (∀ i < n, (bs[i]!.val V 8).toNat = (((sp.allocs[al - sp.base]'(by omega)).bytes.getD (o + i) (.imm 0)).val V 8).toNat) →
          ∃ v, (Concrete.ops c.L c.ftz).load pm ty (.ptr 0 ⟨al, (o : Int)⟩) none = .ok v ∧ SVOK V sv0 v)
    (hdecS : ∀ (hitOf : Nat → DM Arg) (Hit : (Nat → PBV) → Nat → Prop) d0 sv0 d1,
      (∀ j d a d', (hitOf j).run d = .ok (a, d') → d.Sub d' ∧
        ∀ V m0 mf, d'.Cons V m0 mf → (holds V a ↔ Hit V j)) →
      (decS hitOf ((sp.allocs[al - sp.base]'(by omega)).size / n)).run d0 = .ok (sv0, d1) →
      d0.Sub d1 ∧ ∀ V mf, d1.Cons V m0 mf → ∀ pm, PrivOK V sp pm →
        ∀ j0 < (sp.allocs[al - sp.base]'(by omega)).size / n, Hit V j0 → (∀ j < j0, ¬ Hit V j) →
          (∀ i < n, j0 * n + i ∈ (sp.allocs[al - sp.base]'(by omega)).init) →
          ∃ v, (Concrete.ops c.L c.ftz).load pm ty (.ptr 0 ⟨al, ((j0 * n : Nat) : Int)⟩) none = .ok v ∧ SVOK V sv0 v)
    (hrun : (privLoadElem sp.allocs[al - sp.base]! n decC decS off pa).run d = .ok (.ok (sv, pl), d')) :
    d.Sub d' ∧ (∀ o ∈ pa.obls, o ∈ pl.obls) ∧
    pl.th = pa.th ∧ pl.conds = pa.conds ∧ pl.writes = pa.writes ∧ pl.worder = pa.worder ∧
    pl.wcond = pa.wcond ∧ pl.rcond = pa.rcond ∧ pl.reads = pa.reads ∧ pl.regions = pa.regions ∧
    ∀ V mf, d'.Cons V m0 mf → (∀ o ∈ pl.obls, holds V o.1) → ∀ pm, PrivOK V sp pm →
      ∃ v, (Concrete.ops c.L c.ftz).load pm ty (.ptr 0 ⟨al, (off.val V 64).toInt⟩) none = .ok v ∧ SVOK V sv v := by
  have ha_eq : sp.allocs[al - sp.base]! = sp.allocs[al - sp.base]'(by omega) := getElem!_pos sp.allocs _ (by omega)
  rw [ha_eq] at hrun; unfold privLoadElem at hrun
  cases off with
  | imm o =>
    dsimp only at hrun
    split at hrun; · cases (DM.pure_ok hrun).1
    split at hrun; · cases (DM.pure_ok hrun).1
    split at hrun; · cases (DM.pure_ok hrun).1
    rename_i ho63 hon hninit
    obtain ⟨sv0, d1, hdec, hrun⟩ := DM.bind_ok hrun
    obtain ⟨hpair, rfl⟩ := DM.pure_ok hrun; cases hpair
    obtain ⟨sd, vd⟩ := hdecC _ _ _ _ (by simp) hdec
    refine ⟨sd, fun _ h => h, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun V mf hV _ pm hpriv => ?_⟩
    rw [imm_toInt (by omega)]
    exact vd V m0 mf hV pm hpriv o (by omega) (priv_init_all_of_all hninit) fun i hi => by
      rw [getElem!_pos _ i (by simp [hi]), Array.getElem_map, Array.getElem_range]
  | node nid =>
    dsimp only at hrun
    split at hrun; · cases (DM.pure_ok hrun).1
    split at hrun; · exact (DM.throw_ok hrun).elim
    rename_i hSn hS63
    obtain ⟨⟨hitOf, more⟩, d2, hgen, hrun⟩ := DM.bind_ok hrun
    obtain ⟨uobls, d3, huobls, hrun⟩ := DM.bind_ok hrun
    obtain ⟨sv0, d4, hdec, hrun⟩ := DM.bind_ok hrun
    obtain ⟨hpair, rfl⟩ := DM.pure_ok hrun; cases hpair
    let a := sp.allocs[al - sp.base]'(by omega)
    obtain ⟨Hit, sg, hh, hsel⟩ := gatherSel_ok (Nat.le_trans (Nat.div_mul_le_self a.size n) (by dsimp [a]; omega))
      hn0 (by dsimp [a]; omega) hgen
    obtain ⟨su, vu⟩ := privInitObls_ok Hit hh huobls
    obtain ⟨sd, vd⟩ := hdecS hitOf Hit d3 sv d' hh hdec
    refine ⟨sg.trans (su.trans sd),
      fun o h => Array.mem_append.mpr (.inl (Array.mem_append.mpr (.inl h))),
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun V mf hV hob pm hpriv => ?_⟩
    obtain ⟨j0, hj0, hhit0, hlt0, hoff⟩ := hsel V m0 mf (hV.mono (su.trans sd))
      (fun o h => hob o (Array.mem_append.mpr (.inl (Array.mem_append.mpr (.inr h)))))
    have hinit0 := vu V m0 mf (hV.mono sd) (fun o h => hob o (Array.mem_append.mpr (.inr h))) j0 hj0 hhit0
    rw [hoff]; exact vd V mf hV pm hpriv j0 hj0 hhit0 hlt0 hinit0

/-- `explore` after a private load whose `privLoadElem` returned `.ok (sv, pl)`. -/
theorem ex_pload_of_res (hc : ProgOK c p) (hcap : 0 < L.cap)
    {pa pl : Path} {d d' dB d1 : Dag} {ps : Array (Path × PEnd)} {ty : Ty} {al : Nat}
    {offA : Arg} {dst : Nat} {th1 : STh} {obls' : Array (Arg × String)} {sv : SV}
    (hstep : (step c pa.th).run { dag := d, obls := pa.obls } =
      .ok (.pload ty (.ptr 0 al offA) dst th1, { dag := d', obls := obls' }))
    (hsteps : ¬ 2 * pa.th.steps > L.cap)
    (hdB : d'.Sub dB) (hobl : ∀ o ∈ obls', o ∈ pl.obls)
    (hcond : pl.conds = pa.conds) (hwr : pl.writes = pa.writes) (hwo : pl.worder = pa.worder)
    (hwc : pl.wcond = pa.wcond) (hrc : pl.rcond = pa.rcond) (hrd : pl.reads = pa.reads) (hrg : pl.regions = pa.regions)
    (hld : ∀ V mf, dB.Cons V m0 mf → (∀ o ∈ pl.obls, holds V o.1) → ∀ pm, PrivOK V th1.priv pm →
      ∃ v, (Concrete.ops c.L c.ftz).load pm ty (.ptr 0 ⟨al, (offA.val V 64).toInt⟩) none = .ok v ∧ SVOK V sv v)
    (IH : ExOK M c p L shared tg m0 stop { pl with th := { th1 with regs := th1.regs.setIfInBounds dst sv } } dB d1 ps) :
    ExOK M c p L shared tg m0 stop pa d d1 ps :=
  ex_next_priv (pl := { pl with th := { th1 with regs := th1.regs.setIfInBounds dst sv } })
    hc hcap hstep hsteps hdB hcond hobl hwr hwo hwc hrc
    (fun _ h => hrd.symm ▸ h) (fun _ h => hrg.symm ▸ h) IH
    fun V mf hV hobq th _ ⟨ptr, hp, hpriv, hload⟩ => by
      simp only [SVOK] at hp; subst hp
      obtain ⟨v, hv, hsv⟩ := hld V mf (hV.mono IH.1) hobq th.pm hpriv
      obtain ⟨t', he, hok⟩ := hload v sv hv hsv
      exact ⟨t', th.pm, he, hok, step_lane hstep⟩

/-- Unified soundness for `privStoreBytes` (constant or symbolic offset, scalar or composite). -/
theorem privStoreBytes_ok {sp sp' : SPriv} {ty : Ty} {v : SV} {al n : Nat}
    {mkBytes : DM (Array Arg)} {off : Arg} {pa pl : Path} {d d' : Dag}
    (hlo : sp.base ≤ al) (hhi : al < sp.base + sp.allocs.size)
    (hlv : (sp.allocs[al - sp.base]'(by omega)).live = true)
    (hmk : ∀ d0 bs d1, mkBytes.run d0 = .ok (bs, d1) →
      0 < n ∧ d0.Sub d1 ∧ ∀ V mf, d1.Cons V m0 mf → ∀ pm, PrivOK V sp pm → ∀ xv, SVOK V v xv →
        ∀ o, o + n ≤ (sp.allocs[al - sp.base]'(by omega)).size →
          ∀ {bytes' : Std.HashMap Nat Arg} {init' : Std.HashSet Nat},
          (∀ i < n, ((bytes'.getD (o + i) (.imm 0)).val V 8).toNat = (bs[i]!.val V 8).toNat) →
          (∀ j < (sp.allocs[al - sp.base]'(by omega)).size, (j < o ∨ o + n ≤ j) →
            ((bytes'.getD j (.imm 0)).val V 8).toNat = (((sp.allocs[al - sp.base]'(by omega)).bytes.getD j (.imm 0)).val V 8).toNat) →
          (∀ j < (sp.allocs[al - sp.base]'(by omega)).size, (j < o ∨ o + n ≤ j) →
            j ∈ init' → j ∈ (sp.allocs[al - sp.base]'(by omega)).init) →
          ∃ pm', (Concrete.ops c.L c.ftz).store pm ty xv (.ptr 0 ⟨al, (o : Int)⟩) none = .ok pm' ∧
            PrivOK V (sp.setBytes al bytes' init') pm')
    (hrun : (privStoreBytes sp al n mkBytes off pa).run d = .ok (.ok (sp', pl), d')) :
    d.Sub d' ∧ (∀ o ∈ pa.obls, o ∈ pl.obls) ∧
    pl.th = pa.th ∧ pl.conds = pa.conds ∧ pl.writes = pa.writes ∧ pl.worder = pa.worder ∧
    pl.wcond = pa.wcond ∧ pl.rcond = pa.rcond ∧ pl.reads = pa.reads ∧ pl.regions = pa.regions ∧
    ∀ V mf, d'.Cons V m0 mf → (∀ o ∈ pl.obls, holds V o.1) → ∀ pm, PrivOK V sp pm →
      ∀ xv, SVOK V v xv →
        ∃ pm', (Concrete.ops c.L c.ftz).store pm ty xv (.ptr 0 ⟨al, (off.val V 64).toInt⟩) none = .ok pm' ∧
          PrivOK V sp' pm' := by
  have ha_eq : sp.allocs[al - sp.base]! = sp.allocs[al - sp.base]'(by omega) := getElem!_pos sp.allocs _ (by omega)
  unfold privStoreBytes at hrun; dsimp only at hrun; rw [ha_eq] at hrun
  cases off with
  | imm o =>
    dsimp only at hrun
    split at hrun; · cases (DM.pure_ok hrun).1
    split at hrun; · cases (DM.pure_ok hrun).1
    rename_i ho63 hon
    obtain ⟨bs, d1, hbs, hrun⟩ := DM.bind_ok hrun
    obtain ⟨hpair, rfl⟩ := DM.pure_ok hrun; cases hpair
    obtain ⟨_, s1, v1⟩ := hmk d bs d' hbs
    refine ⟨s1, fun _ h => h, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun V mf hV _ pm hpriv xv hxv => ?_⟩
    rw [imm_toInt (by omega)]; unfold writePrivConst; rw [ha_eq]
    obtain ⟨hin, hout⟩ := priv_foldl_insert (sp.allocs[al - sp.base]'(by omega)).bytes o (fun i => bs[i]!) n
    exact v1 V mf hV pm hpriv xv hxv o (by omega)
      (fun i hi => by rw [hin i hi]) (fun j _ hj => by rw [hout j hj])
      (fun j _ hj hmem => priv_foldl_init _ o n j hmem hj)
  | node nid =>
    dsimp only at hrun
    split at hrun; · cases (DM.pure_ok hrun).1
    split at hrun; · exact (DM.throw_ok hrun).elim
    rename_i hSn hS63
    obtain ⟨bs, d1, hbs, hrun⟩ := DM.bind_ok hrun
    obtain ⟨⟨hitOf, more⟩, d2, hgen, hrun⟩ := DM.bind_ok hrun
    obtain ⟨bytes', d3, hscat, hrun⟩ := DM.bind_ok hrun
    obtain ⟨hpair, rfl⟩ := DM.pure_ok hrun; cases hpair
    obtain ⟨hn0, s1, v1⟩ := hmk d bs d1 hbs
    let a := sp.allocs[al - sp.base]'(by omega)
    obtain ⟨Hit, sg, hh, hsel⟩ := selOf_ok (Nat.le_trans (Nat.div_mul_le_self a.size n) (by dsimp [a]; omega))
      hn0 (by dsimp [a]; omega) hgen
    obtain ⟨s3, vscat⟩ := privScatterStore_ok (m0 := m0) Hit hh hscat
    refine ⟨s1.trans (sg.trans s3), fun o h => Array.mem_append.mpr (.inl h),
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun V mf hV hob pm hpriv xv hxv => ?_⟩
    obtain ⟨j0, hj0, hhit0, huniq, hoff⟩ := hsel V m0 mf (hV.mono s3) (fun o h => hob o (Array.mem_append.mpr (.inr h)))
    obtain ⟨hin, hout⟩ := vscat V mf hV j0 hj0 hhit0 huniq
    rw [hoff]
    exact v1 V mf (hV.mono (sg.trans s3)) pm hpriv xv hxv (j0 * n) (div_mul_succ_le hj0)
      hin (fun j _ hj => hout j hj) (fun _ _ _ h => h)

/-- `explore` after a private store whose `privStoreBytes` returned `.ok (priv', pl)`. -/
theorem ex_pstore_of_res (hc : ProgOK c p) (hcap : 0 < L.cap)
    {pa pl : Path} {d d' dB d1 : Dag} {ps : Array (Path × PEnd)} {ty : Ty} {v : SV} {al : Nat}
    {offA : Arg} {th1 : STh} {obls' : Array (Arg × String)} {priv' : SPriv}
    (hstep : (step c pa.th).run { dag := d, obls := pa.obls } =
      .ok (.pstore ty v (.ptr 0 al offA) th1, { dag := d', obls := obls' }))
    (hsteps : ¬ 2 * pa.th.steps > L.cap)
    (hdB : d'.Sub dB) (hobl : ∀ o ∈ obls', o ∈ pl.obls)
    (hcond : pl.conds = pa.conds) (hwr : pl.writes = pa.writes) (hwo : pl.worder = pa.worder)
    (hwc : pl.wcond = pa.wcond) (hrc : pl.rcond = pa.rcond) (hrd : pl.reads = pa.reads) (hrg : pl.regions = pa.regions)
    (hst : ∀ V mf, dB.Cons V m0 mf → (∀ o ∈ pl.obls, holds V o.1) → ∀ pm, PrivOK V th1.priv pm →
      ∀ xv, SVOK V v xv →
        ∃ pm', (Concrete.ops c.L c.ftz).store pm ty xv (.ptr 0 ⟨al, (offA.val V 64).toInt⟩) none = .ok pm' ∧
          PrivOK V priv' pm')
    (IH : ExOK M c p L shared tg m0 stop { pl with th := { th1 with priv := priv' } } dB d1 ps) :
    ExOK M c p L shared tg m0 stop pa d d1 ps :=
  ex_next_priv (pl := { pl with th := { th1 with priv := priv' } })
    hc hcap hstep hsteps hdB hcond hobl hwr hwo hwc hrc
    (fun _ h => hrd.symm ▸ h) (fun _ h => hrg.symm ▸ h) IH
    fun V mf hV hobq th _ ⟨xv, ptr, hxv, hp, hpriv, hstore⟩ => by
      simp only [SVOK] at hp; subst hp
      obtain ⟨pm', hst', hpr'⟩ := hst V mf (hV.mono IH.1) hobq th.pm hpriv xv hxv
      obtain ⟨t', he, hok⟩ := hstore pm' priv' hst' hpr'
      exact ⟨t', pm', he, hok, step_lane hstep⟩

/-- Private load of a composite type (`decodeBytes` simulates `Concrete.ops.load`). -/
theorem priv_load_comp (L : Layout) (ftz : Bool) {ty : Ty} {n : Nat}
    (hcsz : codecSize L ty = some n) {bs : Array Arg} (hbsz : bs.size = n)
    {d d' : Dag} {sv : SV} (hdec : (decodeBytes L ty bs).run d = .ok (sv, d')) :
    0 < n ∧ d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf →
      ∀ {sp : SPriv} {pm : Concrete.Priv} (_hp : PrivOK V sp pm) {al o : Nat}
        (hlo : sp.base ≤ al) (hhi : al < sp.base + sp.allocs.size)
        (_hlv : (sp.allocs[al - sp.base]'(by omega)).live = true)
        (_hb : o + n ≤ (sp.allocs[al - sp.base]'(by omega)).size)
        (_hinit : ∀ i < n, o + i ∈ (sp.allocs[al - sp.base]'(by omega)).init),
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
    (fun i hi => by rw [getElem!_pos pm.mem.allocs (al - sp.base) hk2, (ha.2.2.2.2 (o + i) (by omega) (hinit i (by omega))).1]; exact hbytes i (by omega))
    (fun i hi => by rw [getElem!_pos pm.mem.allocs (al - sp.base) hk2, (ha.2.2.2.2 (o + i) (by omega) (hinit i (by omega))).2]; exact stInit_clean)
  exact ⟨v, by simp only [Concrete.ops, hloc, Mem.load, hti, hts, hacc, hdv, bind, Except.bind, pure, Except.pure, Except.mapError], hsv⟩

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
  obtain ⟨dB, sB, hencC, _, _, hbytes, -, hinitS⟩ := venc V m0 mf hc xv hxv
  have hk1 : al - sp.base < sp.allocs.size := by omega
  have hk2 : al - sp.base < pm.mem.allocs.size := by rw [hp.2.2.1]; exact hk1
  have ha := hp.2.2.2 (al - sp.base) hk1 hk2
  have hloc := priv_loc_ok hp (off := (o : Int)) hlo hhi
  have hacc := mem_access_priv hp (n := n) (w := true) hlo hhi hlv hb
  have hsz_d : (copyIn pm.mem.allocs[al - sp.base]!.data o dB 0 n).size = (sp.allocs[al - sp.base]).size := by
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
    unfold Mem.store; simp only [hti, hts, hacc, hencC, bind, Except.bind, pure, Except.pure]
    congr 1; congr 1; apply Array.ext <;> simp [Array.set!_eq_setIfInBounds, a']
  refine ⟨{ pm with mem := { allocs := pm.mem.allocs.set! (al - sp.base) a' } },
    by simp only [Concrete.ops, hloc, hst_eq, bind, Except.bind, pure, Except.pure, Except.mapError],
    priv_update_alloc_ok hp hlo hhi hsz_d hsz_s fun j hj hmem => ?_⟩
  have hj_d : j < pm.mem.allocs[al - sp.base]!.data.size := by
    rw [getElem!_pos pm.mem.allocs (al - sp.base) hk2, ha.2.2.1]; exact hj
  have hj_s : j < pm.mem.allocs[al - sp.base]!.state.size := by rw [pm.mem.allocs[al - sp.base]!.wf]; exact hj_d
  rw [get!_copyIn, get!_copyIn]
  by_cases hcond : o ≤ j ∧ j < o + n
  · simp only [hcond, hj_d, hj_s, and_self, Nat.add_zero, ↓reduceIte]
    have h2 := hin (j - o) (by omega); rw [show o + (j - o) = j by omega] at h2
    exact ⟨by simpa [h2] using hbytes (j - o) (by omega), hinitS ti hdense hti hts (j - o) (by omega)⟩
  · have hnot1 : ¬ (o + 0 ≤ j ∧ j < o + 0 + n ∧ j < pm.mem.allocs[al - sp.base]!.data.size) := by omega
    have hnot2 : ¬ (o + 0 ≤ j ∧ j < o + 0 + n ∧ j < pm.mem.allocs[al - sp.base]!.state.size) := by omega
    have hmem0 := hinit_out j hj (by omega) hmem
    rw [ite_eq_right hnot1, ite_eq_right hnot2, getElem!_pos pm.mem.allocs (al - sp.base) hk2]
    exact ⟨by rw [(ha.2.2.2.2 j hj hmem0).1, ← hout j hj (by omega)], (ha.2.2.2.2 j hj hmem0).2⟩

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
      ({ pa with obls := obls', th := { th1 with priv := writePrivConst th1.priv al o n (fun _ => v) } } : Path) d' d1 ps) :
    ExOK M c p L shared tg m0 stop pa d d1 ps :=
  ex_next_priv (pl := { pa with obls := obls', th := { th1 with priv := writePrivConst th1.priv al o n (fun _ => v) } })
    hc hcap hstep hsteps (Dag.Sub.refl _) rfl (fun _ h => h) rfl rfl rfl rfl (fun _ h => h) (fun _ h => h) IH
    fun V _ _ _ th _ ⟨_, _, hpriv, hms⟩ => by
      have ha_eq : th1.priv.allocs[al - th1.priv.base]! = th1.priv.allocs[al - th1.priv.base]'(by omega) := getElem!_pos _ _ (by omega)
      let a := th1.priv.allocs[al - th1.priv.base]'(by omega)
      obtain ⟨hin, hout⟩ := priv_foldl_insert a.bytes o (fun _ => v) n
      obtain ⟨m', hm', hpr'⟩ := priv_memset_ok hpriv (al := al) (o := o) (n := n) (v := v)
        (c := (Int.u64 (v.val V 8)).toUInt8) (u64_toUInt8_toNat _) hlo hhi hlv hb
        (fun i hi => by rw [hin i hi]) (fun j _ hj => by rw [hout j hj])
        (fun j _ hj hmem => priv_foldl_init a.init o n j hmem hj)
      have hloc := priv_loc_ok hpriv (off := (o : Int)) hlo hhi
      rw [← imm_toInt ho] at hloc hm'
      have hwp : writePrivConst th1.priv al o n (fun _ => v) =
          th1.priv.setBytes al ((List.range n).foldl (fun m i => m.insert (o + i) v) a.bytes)
            ((List.range n).foldl (fun s i => s.insert (o + i)) a.init) := by unfold writePrivConst; rw [ha_eq]
      obtain ⟨t', he, hok⟩ := hms { th.pm with mem := m' } _ ⟨_, hloc, m', hm', rfl⟩ (hwp ▸ hpr')
      exact ⟨t', { th.pm with mem := m' }, he, hok, step_lane hstep⟩

/-- Shared `ExOK` lifting combinator for `ex_memset_shared` and `ex_memcpy_ps`. -/
private theorem ex_shared_store_run (hc : ProgOK c p) (hcap : 0 < L.cap)
    {pa : Path} {d d' d1 : Dag} {ps : Array (Path × PEnd)} {oS : SOut} {th1 : STh}
    {obls' : Array (Arg × String)} {byteAt : Nat → Arg} {as al o n S : Nat}
    (hstep : (step c pa.th).run { dag := d, obls := pa.obls } = .ok (oS, { dag := d', obls := obls' }))
    (hsteps : ¬ 2 * pa.th.steps > L.cap)
    (hSz : L.sizes.get? (as, al) = some S) (hon : o + n ≤ S)
    (IH : ExOK M c p L shared tg m0 stop { writeConstShared as al o n byteAt { pa with obls := obls' } with th := th1 } d' d1 ps)
    (hrun : ∀ V mf, d1.Cons V m0 mf → ∀ th : CTh, GThOK V pa.th th → th.t.steps < L.cap →
      StepSim V c th.pm oS (Eval.step (Concrete.ops c.L c.ftz) (yprog p) GroupEval.noHook th.t th.pm ()) →
      ∃ (bsC : ByteArray) (t' : Thread) (line : Nat),
        0 < bsC.size ∧ bsC.size = n ∧
        (∀ i < n, (bsC.data[i]!).toNat = ((byteAt i).val V 8).toNat) ∧
        GThOK V th1 (GroupEval.resumed { th with t := t', pm := th.pm } none) ∧
        nxOf M c p L.cap th = .store ⟨as, al, ((o : Int)).toNat⟩ bsC line (GroupEval.resumed { th with t := t', pm := th.pm } none) ∧
        ∀ f', GroupEval.next.go (M := M) (Concrete.ops c.L c.ftz) (Concrete.codec c.L c.ftz)
          L.cap (yprog p) (f' + 1) th = nxOf M c p L.cap th) :
    ExOK M c p L shared tg m0 stop pa d d1 ps := by
  obtain ⟨hsub, hobl⟩ := step_ext hstep
  obtain ⟨⟨F3, F5⟩, hwc_step, hwc_in, hmem_wr, hoff_wr⟩ :=
    writeConstShared_writeN_ok { pa with obls := obls' } byteAt as al o n shared tg m0
  let pS : Path := { writeConstShared as al o n byteAt { pa with obls := obls' } with th := th1 }
  have e0 : Ext pa pS :=
    ⟨⟨#[], by simp [pS, writeConstShared]⟩, hobl, F3, fun _ h => h, fun _ h => h, fun hw => (F5 hw).2⟩
  obtain ⟨s1, hext, hall⟩ := IH
  refine ⟨hsub.trans s1, fun q hq => ⟨e0.trans (hext q hq).1, (hext q hq).2⟩, fun V mf hV => ?_⟩
  obtain ⟨cov, pw, hwm, fol⟩ := hall V mf hV
  refine ⟨cov, pw, fun q hq l => ⟨fun hl => (hwm q hq l).1 (hwc_step V l hl), (hwm q hq l).2⟩,
    fun q hq hpc hob hnf th Mm hth hmem hw hcont => ?_⟩
  obtain ⟨hss, hlt⟩ := step_follow hc hcap hstep hsteps s1 hV
    (fun y hy => hob y ((hext q hq).1.obls y hy)) hth
  obtain ⟨bsC, t', line, hpos, hbsC_sz, hbyte, hg2, hns, hgo⟩ := hrun V mf hV th hth hlt hss
  have hsr := GroupLink.store_run (nxOf M c p L.cap) (bs := bsC) hpos
    ⟨as, al, ((o : Int)).toNat⟩ line (GroupEval.resumed { th with t := t', pm := th.pm } none) Mm
  have hmem2 : MemOK V m0 tg (PView pS shared) (writeN Mm ⟨as, al, ((o : Int)).toNat⟩ bsC bsC.size) :=
    hmem_wr V Mm bsC hbsC_sz hmem hbyte
  obtain ⟨_, k, x', M', W, R, hst, hW, hR, hB, hM, hun, hend⟩ :=
    fol q hq hpc hob hnf _ _ hg2 hmem2 (F5 hw).2 hcont
  refine ⟨fun f hf => by cases f with | zero => omega | succ f' => exact hgo f',
    bsC.size + k, x', M',
    fun a => (∃ i < bsC.size, a = (⟨as, al, ((o : Int)).toNat⟩ : Loc).add i) ∨ W a,
    fun a => False ∨ R a, by rw [hns]; exact GroupLink.Steps.trans _ hsr hst,
    ?_, ?_, ?_, hM, ?_, hend⟩
  · rintro a (⟨i, hi, rfl⟩ | h)
    · rw [loc_add_sloc]
      exact ⟨(hext q hq).1.worder _ ((F5 hw).1 i (by omega)), (hwm q hq _).1 (hwc_in V i (by omega))⟩
    · exact hW a h
  · rintro a (h | h); exact h.elim; exact hR a h
  · rintro a ((⟨i, hi, rfl⟩ | h) | (h | h))
    · exact ⟨S, hSz, by simp [Loc.add]; omega⟩
    · exact hB a (.inl h)
    · exact h.elim
    · exact hB a (.inr h)
  · intro a ha; rw [hun a ha]
    exact hoff_wr Mm bsC q.1.worder hbsC_sz hw (hext q hq).1.worder a ha

/-- `explore` after a shared `llvm.memset`. -/
theorem ex_memset_shared (hc : ProgOK c p) (hcap : 0 < L.cap)
    {pa : Path} {d d' d1 : Dag} {ps : Array (Path × PEnd)} {v : Arg} {as al o n S : Nat}
    {th1 : STh} {obls' : Array (Arg × String)}
    (hstep : (step c pa.th).run { dag := d, obls := pa.obls } =
      .ok (.memset v (.ptr as al (.imm o)) n th1, { dag := d', obls := obls' }))
    (hsteps : ¬ 2 * pa.th.steps > L.cap)
    (has : 0 < as) (has3 : as ≤ 3) (hSz : L.sizes.get? (as, al) = some S)
    (ho : o < 2 ^ 63) (hon : o + n ≤ S)
    (IH : ExOK M c p L shared tg m0 stop { writeConstShared as al o n (fun _ => v) { pa with obls := obls' } with th := th1 } d' d1 ps) :
    ExOK M c p L shared tg m0 stop pa d d1 ps :=
  ex_shared_store_run hc hcap hstep hsteps hSz hon IH fun V _ _ th hth hlt ⟨hn0, hn64, hrest⟩ => by
    have hsh_ex : ∃ t' name rty vs line w,
        Eval.step (Concrete.ops c.L c.ftz) (yprog p) GroupEval.noHook th.t th.pm () =
          .stop (.call name rty vs line) t' th.pm () ∧
        name.startsWith "llvm.memset" = true ∧ notOtherCall name ∧
        vs[0]? = some (.ptr as ⟨al, ((Arg.imm o).val V 64).toInt⟩) ∧
        vs[1]? = some (.int 8 (Int.u64 (v.val V 8))) ∧
        vs[2]? = some (.int w (UInt64.ofNat n)) ∧ ThOK V th1 t' th.pm := by
      cases as with | zero => omega | succ _ => exact hrest.2.2
    obtain ⟨t', name, rty, vs, line, w, he, hms_sw, hno, h0, h1, h2, hok⟩ := hsh_ex
    rw [imm_toInt ho] at h0
    let bsC : ByteArray := ⟨Array.replicate n (Int.u64 (v.val V 8)).toUInt8⟩
    have hbsC_sz : bsC.size = n := by simp [bsC, ByteArray.size]
    refine ⟨bsC, t', line, by omega, hbsC_sz, fun i hi => ?_,
      gth_resumed_none hth hok (lane_of_stop hth he (step_lane hstep)),
      GroupLink.next_memset (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz)
        L.cap hth.stage hth.spin hth.cap hlt he hms_sw hno h0 h1 h2 hn0 hn64 has has3 (by omega),
      fun f' => GroupLink.go_memset (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz)
        L.cap hth.stage hth.spin hth.cap hlt he hms_sw hno h0 h1 h2 hn0 hn64 has has3 (by omega) f'⟩
    rw [getElem!_pos bsC.data i (by simp [bsC, hi])]
    simpa [bsC] using u64_toUInt8_toNat (v.val V 8)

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
      ({ pa with obls := obls', th := { th1 with priv := (writePrivConst th1.priv alD oD n
          (fun i => ((Array.range n).map fun j => (th1.priv.allocs[alS - th1.priv.base]!).bytes.getD (oS + j) (.imm 0))[i]!)) } } : Path) d' d1 ps) :
    ExOK M c p L shared tg m0 stop pa d d1 ps :=
  ex_next_priv (pl := { pa with obls := obls', th := { th1 with priv := (writePrivConst th1.priv alD oD n
      (fun i => ((Array.range n).map fun j => (th1.priv.allocs[alS - th1.priv.base]!).bytes.getD (oS + j) (.imm 0))[i]!)) } })
    hc hcap hstep hsteps (Dag.Sub.refl _) rfl (fun _ h => h) rfl rfl rfl rfl (fun _ h => h) (fun _ h => h) IH
    fun V _ _ _ th _ ⟨_, _, hpriv, hmc⟩ => by
      have haS_eq : th1.priv.allocs[alS - th1.priv.base]! = th1.priv.allocs[alS - th1.priv.base]'(by omega) := getElem!_pos _ _ (by omega)
      have haD_eq : th1.priv.allocs[alD - th1.priv.base]! = th1.priv.allocs[alD - th1.priv.base]'(by omega) := getElem!_pos _ _ (by omega)
      let aS := th1.priv.allocs[alS - th1.priv.base]'(by omega)
      let aD := th1.priv.allocs[alD - th1.priv.base]'(by omega)
      let bs := (Array.range n).map fun j => aS.bytes.getD (oS + j) (.imm 0)
      obtain ⟨hin, hout⟩ := priv_foldl_insert aD.bytes oD (fun i => bs[i]!) n
      obtain ⟨m', hm', hpr'⟩ := priv_memcpy_ok hpriv hloD hhiD hlvD hbD hloS hhiS hlvS hbS hinitS
        (fun i hi => by rw [hin i hi, getElem!_pos bs i (by simp [bs, hi])]; simp [bs]; rfl)
        (fun j _ hj => by rw [hout j hj])
        (fun j _ hj hmem => priv_foldl_init aD.init oD n j hmem hj)
      have hlocD := priv_loc_ok hpriv (off := (oD : Int)) hloD hhiD
      have hlocS := priv_loc_ok hpriv (off := (oS : Int)) hloS hhiS
      rw [← imm_toInt hoD] at hlocD hm'; rw [← imm_toInt hoS] at hlocS hm'
      have hwp : writePrivConst th1.priv alD oD n
          (fun i => ((Array.range n).map fun j => (th1.priv.allocs[alS - th1.priv.base]!).bytes.getD (oS + j) (.imm 0))[i]!) =
          th1.priv.setBytes alD ((List.range n).foldl (fun m i => m.insert (oD + i) bs[i]!) aD.bytes)
            ((List.range n).foldl (fun s i => s.insert (oD + i)) aD.init) := by
        unfold writePrivConst; rw [haD_eq, haS_eq]
      obtain ⟨t', he, hok⟩ := hmc { th.pm with mem := m' } _ ⟨_, _, hlocD, hlocS, m', hm', rfl⟩ (hwp ▸ hpr')
      exact ⟨t', { th.pm with mem := m' }, he, hok, step_lane hstep⟩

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
      { writeConstShared asD alD oD n
          (fun i => ((Array.range n).map fun j => (th1.priv.allocs[alS - th1.priv.base]!).bytes.getD (oS + j) (.imm 0))[i]!)
          { pa with obls := obls' } with th := th1 } d' d1 ps) :
    ExOK M c p L shared tg m0 stop pa d d1 ps :=
  ex_shared_store_run hc hcap hstep hsteps hSD hoDS IH fun V _ _ th hth hlt ⟨hn0, hn64, hrest⟩ => by
    have haS_eq : th1.priv.allocs[alS - th1.priv.base]! = th1.priv.allocs[alS - th1.priv.base]'(by omega) := getElem!_pos _ _ (by omega)
    have hsh_ex : (c.L.info (.int 8)).toOption.map (·.alloc) = some 1 ∧
        ∃ t' name rty vs line w,
          Eval.step (Concrete.ops c.L c.ftz) (yprog p) GroupEval.noHook th.t th.pm () =
            .stop (.call name rty vs line) t' th.pm () ∧
          (name.startsWith "llvm.memcpy" = true ∨ name.startsWith "llvm.memmove" = true) ∧
          name.startsWith "llvm.memset" = false ∧ notOtherCall name ∧
          vs[0]? = some (.ptr asD ⟨alD, ((Arg.imm oD).val V 64).toInt⟩) ∧
          vs[1]? = some (.ptr 0 ⟨alS, ((Arg.imm oS).val V 64).toInt⟩) ∧
          vs[2]? = some (.int w (UInt64.ofNat n)) ∧ ThOK V th1 t' th.pm := by
      cases asD with | zero => omega | succ _ => exact ⟨hrest.2.2.2.1 (by simp), hrest.2.2.2.2⟩
    obtain ⟨hi8, t', name, rty, vs, line, w, he, hmc_sw, hnms, hno, h0, h1, h2, hok⟩ := hsh_ex
    rw [imm_toInt hoD] at h0; rw [imm_toInt hoS] at h1
    obtain ⟨_, bsC, hld, henc, hbsC_sz, hbyteC⟩ := priv_loadBytes_ok hok.priv c.L hi8 c.ftz hloS hhiS hlvS hbS hinitS
    refine ⟨bsC, t', line, by omega, hbsC_sz, fun i hi => ?_,
      gth_resumed_none hth hok (lane_of_stop hth he (step_lane hstep)),
      GroupLink.next_memcpy_ps (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz)
        L.cap hth.stage hth.spin hth.cap hlt he hmc_sw hnms hno (fun _ => rfl) (fun _ => rfl)
        h0 h1 h2 hn0 hn64 hasD hasD3 (by omega) hld henc hbsC_sz,
      fun f' => GroupLink.go_memcpy_ps (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz)
        L.cap hth.stage hth.spin hth.cap hlt he hmc_sw hnms hno (fun _ => rfl) (fun _ => rfl)
        h0 h1 h2 hn0 hn64 hasD hasD3 (by omega) hld henc hbsC_sz f'⟩
    rw [hbyteC i hi, haS_eq, getElem!_pos _ i (by simp [hi])]; simp

private theorem readBytes_ok (hinit : InitOK init tg m0) {pa : Path} {obls' : Array (Arg × String)}
    {asS alS oS n : Nat} {d' d2 : Dag} {bl : List Arg}
    (hbl : (((Array.range n).map fun i => ({ space := asS, alloc := alS, off := oS + i } : Loc)).toList.mapM
      ({ pa with obls := obls' }.byte shared init)).run d' = .ok (bl, d2)) :
    d'.Sub d2 ∧ bl.length = n ∧ ∀ V mf, d2.Cons V m0 mf → ∀ Mm, MemOK V m0 tg (PView pa shared) Mm →
      ∀ i < n, (Mm ⟨asS, alS, oS + i⟩).toNat = (bl.toArray[i]!.val V 8).toNat := by
  obtain ⟨s2, hlen, vbl⟩ := DM.mapM_ok
    (fun (l : Loc) (a : Arg) (d : Dag) => ∀ (V : Nat → PBV) (mf : Loc → UInt8), d.Cons V m0 mf →
      ∀ Mm, MemOK V m0 tg (PView pa shared) Mm → (Mm l).toNat = (a.val V 8).toNat)
    (fun _ _ _ _ e => byte_val hinit e)
    (fun _ _ _ _ hp hs V mf hc => hp V mf (hc.mono hs)) _ _ _ _ hbl
  have hbl_n : bl.length = n := by simpa using hlen
  refine ⟨s2, hbl_n, fun V mf hc Mm hm i hi => ?_⟩
  rw [getElem!_pos bl.toArray i (by simpa [hbl_n] using hi), List.getElem_toArray]
  simpa using vbl i (by omega) (by simp [hi]) V mf hc Mm hm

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
       ({ pa with obls := obls', reads := r, rcond := rc, th := { th1 with priv := writePrivConst th1.priv alD oD n (fun i => bl.toArray[i]!) } } : Path)) d2 d1 ps) :
    ExOK M c p L shared tg m0 stop pa d d1 ps := by
  obtain ⟨hsub, hobl⟩ := step_ext hstep
  have haD_eq : th1.priv.allocs[alD - th1.priv.base]! = th1.priv.allocs[alD - th1.priv.base]'(by omega) := getElem!_pos _ _ (by omega)
  let ls := (Array.range n).map fun i => ({ space := asS, alloc := alS, off := oS + i } : Loc)
  let aD := th1.priv.allocs[alD - th1.priv.base]'(by omega)
  let bytes' := (List.range n).foldl (fun m i => m.insert (oD + i) bl.toArray[i]!) aD.bytes
  let init' := (List.range n).foldl (fun s i => s.insert (oD + i)) aD.init
  have hwp : writePrivConst th1.priv alD oD n (fun i => bl.toArray[i]!) = th1.priv.setBytes alD bytes' init' := by
    unfold writePrivConst; rw [haD_eq]
  rw [hwp] at IH
  obtain ⟨hcr1, hcr2, hcr3, hcr4⟩ := addConstReads_spec ls pa.reads pa.rcond
  obtain ⟨s2, hbl_n, vbl⟩ := readBytes_ok hinit hbl
  have e0 : Ext pa { pa with obls := obls', reads := (addConstReads ls pa.reads pa.rcond).1, rcond := (addConstReads ls pa.reads pa.rcond).2, th := { th1 with priv := th1.priv.setBytes alD bytes' init' } } :=
    ⟨⟨#[], by simp⟩, hobl, fun _ h => h, hcr1, fun _ h => h, id⟩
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
        vs[2]? = some (.int w (UInt64.ofNat n)) ∧ ThOK V th1 t' th.pm := by
    cases asS with | zero => omega | succ _ => exact ⟨hrest.2.2.2.1 (by simp), hrest.2.2.2.2⟩
  obtain ⟨hi8, t', name, rty, vs, line, w, he, hmc_sw, hnms, hno, h0, h1, h2, hok⟩ := hsh_ex
  rw [imm_toInt hoD] at h0; rw [imm_toInt hoS] at h1
  have hnl := GroupLink.next_memcpy_sp (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz)
    L.cap hth.stage hth.spin hth.cap hlt he hmc_sw hnms hno (fun _ => rfl) (fun _ => rfl)
    h0 h1 h2 hn0 hn64 hasS hasS3 (by omega)
  let bsRead : ByteArray := ⟨((List.range n).map fun i => Mm ((⟨asS, alS, ((oS : Int)).toNat⟩ : Loc).add i)).toArray⟩
  have hadd : ∀ i, (⟨asS, alS, ((oS : Int)).toNat⟩ : Loc).add i = ⟨asS, alS, oS + i⟩ := fun _ => by simp [Loc.add]
  obtain ⟨hin, hout⟩ := priv_foldl_insert aD.bytes oD (fun i => bl.toArray[i]!) n
  have hin' : ∀ i < n, ((bytes'.getD (oD + i) (.imm 0)).val V 8).toNat = (bsRead.data[i]!).toNat := fun i hi => by
    rw [hin i hi, getElem!_pos bsRead.data i (by simp [bsRead, hi])]
    simp only [bsRead, List.getElem_toArray, List.getElem_map, List.getElem_range, hadd]
    exact (vbl V mf (hV.mono s1) Mm hmem i hi).symm
  obtain ⟨vC, pm', hdec, hst', hpr'⟩ := priv_storeBytes_ok hok.priv c.L hi8 c.ftz
    (bs := bsRead) (by simp [bsRead, ByteArray.size]) hloD hhiD hlvD hbD hin'
    (fun j _ hj => by rw [hout j hj]) (fun j _ hj hmem => priv_foldl_init aD.init oD n j hmem hj)
  have hlr := GroupLink.load_run (nxOf M c p L.cap) (n := n) hn0 ⟨asS, alS, ((oS : Int)).toNat⟩ line
    { th with t := t', pm := th.pm }
    (fun th bs =>
      match (Concrete.codec c.L c.ftz).dec (GroupEval.bytesTy n) bs >>=
          fun v => (Concrete.ops c.L c.ftz).store th.pm (GroupEval.bytesTy n) v (.ptr 0 ⟨alD, (oD : Int)⟩) none with
      | .ok pm => GroupEval.resumed { th with pm } none
      | .error f => GroupEval.failed th f line) Mm
  have hcont_eq : (match (Concrete.codec c.L c.ftz).dec (GroupEval.bytesTy n) bsRead >>=
        fun v => (Concrete.ops c.L c.ftz).store ({ th with t := t', pm := th.pm } : CTh).pm (GroupEval.bytesTy n) v (.ptr 0 ⟨alD, (oD : Int)⟩) none with
      | .ok pm => GroupEval.resumed { ({ th with t := t', pm := th.pm } : CTh) with pm } none
      | .error f => GroupEval.failed { th with t := t', pm := th.pm } f line) =
      GroupEval.resumed { th with t := t', pm := pm' } none := by
    simp only [bind, Except.bind, hdec, hst']
  dsimp only at hlr; rw [hcont_eq] at hlr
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
  · unfold nxOf at hst hlr ⊢; rw [hnl]
    refine GroupLink.Steps.trans _ ?_ hst
    refine Eq.mp (congrArg (fun k => GroupLink.Steps (Phases.proj (kstep (GroupEval.next (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz) L.cap)))
      ({ y := Group.Yield.load ⟨asS, alS, ((oS : Int)).toNat⟩ n line { th with t := t', pm := th.pm } k, i := 0, acc := #[] }, Mm)
      n ({ y := GroupEval.next (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz) L.cap (GroupEval.resumed { th with t := t', pm := pm' } none), i := 0, acc := #[] }, Mm)
      (fun _ => False) (fun a => ∃ i < n, a = (⟨asS, alS, ((oS : Int)).toNat⟩ : Loc).add i)) ?_) hlr
    funext th' bs'
    cases ((Concrete.codec c.L c.ftz).dec (GroupEval.bytesTy n) bs' >>=
      fun v => (Concrete.ops c.L c.ftz).store th'.pm (GroupEval.bytesTy n) v (.ptr 0 ⟨alD, (oD : Int)⟩) none) <;> rfl
  · rintro a (h | h); exact h.elim; exact hW a h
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
       { writeConstShared asD alD oD n (fun i => bl.toArray[i]!) { pa with obls := obls', reads := r, rcond := rc } with th := th1 }) d2 d1 ps) :
    ExOK M c p L shared tg m0 stop pa d d1 ps := by
  obtain ⟨hsub, hobl⟩ := step_ext hstep
  let ls := (Array.range n).map fun i => ({ space := asS, alloc := alS, off := oS + i } : Loc)
  obtain ⟨hcr1, hcr2, hcr3, hcr4⟩ := addConstReads_spec ls pa.reads pa.rcond
  let p1 : Path := { pa with obls := obls', reads := (addConstReads ls pa.reads pa.rcond).1, rcond := (addConstReads ls pa.reads pa.rcond).2 }
  let p2 : Path := { writeConstShared asD alD oD n (fun i => bl.toArray[i]!) p1 with th := th1 }
  obtain ⟨s2, hbl_n, vbl⟩ := readBytes_ok hinit hbl
  obtain ⟨⟨F3, F5⟩, hwc_step, hwc_in, hmem_wr, hoff_wr⟩ :=
    writeConstShared_writeN_ok p1 (fun i => bl.toArray[i]!) asD alD oD n shared tg m0
  have e0 : Ext pa p2 := ⟨⟨#[], by simp [p2, p1, writeConstShared]⟩, hobl, F3, hcr1, fun _ h => h, fun hw => (F5 hw).2⟩
  obtain ⟨s1, hext, hall⟩ := IH
  refine ⟨hsub.trans (s2.trans s1), fun q hq => ⟨e0.trans (hext q hq).1, (hext q hq).2⟩, fun V mf hV => ?_⟩
  obtain ⟨cov, pw, hwm, fol⟩ := hall V mf hV
  refine ⟨cov, pw, fun q hq l => ⟨fun hl => (hwm q hq l).1 (hwc_step V l hl), fun hl => (hwm q hq l).2 (hcr3 V l hl)⟩,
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
      vs[2]? = some (.int w (UInt64.ofNat n)) ∧ ThOK V th1 t' th.pm := by
    cases asD with | zero => omega | succ _ => exact hrest.2.2.2.2
  obtain ⟨t', name, rty, vs, line, w, he, hmc_sw, hnms, hno, h0, h1, h2, hok⟩ := hsh_ex
  rw [imm_toInt hoD] at h0; rw [imm_toInt hoS] at h1
  have hnl := GroupLink.next_memcpy_ss (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz)
    L.cap hth.stage hth.spin hth.cap hlt he hmc_sw hnms hno (fun _ => rfl) (fun _ => rfl)
    h0 h1 h2 hn0 hn64 hasD hasD3 (by omega) hasS hasS3 (by omega)
  let cont := fun (th : CTh) (bs : ByteArray) =>
    { th with stage := .stores (GroupEval.storesOf ⟨asD, alD, ((oD : Int)).toNat⟩ n bs) line }
  have hlr := GroupLink.load_run (nxOf M c p L.cap) (n := n) hn0 ⟨asS, alS, ((oS : Int)).toNat⟩ line
    { th with t := t', pm := th.pm } cont Mm
  let bsRead : ByteArray := ⟨((List.range n).map fun i => Mm ((⟨asS, alS, ((oS : Int)).toNat⟩ : Loc).add i)).toArray⟩
  have haddS : ∀ i, (⟨asS, alS, ((oS : Int)).toNat⟩ : Loc).add i = ⟨asS, alS, oS + i⟩ := fun _ => by simp [Loc.add]
  have hbsRead_sz : bsRead.size = n := by simp [bsRead, ByteArray.size]
  let thMid : CTh := { th with t := t', pm := th.pm, stage := .stores [(⟨asD, alD, ((oD : Int)).toNat⟩, bsRead)] line }
  have hcont_eq : cont { th with t := t', pm := th.pm } bsRead = thMid := by
    simp [cont, GroupEval.storesOf, hbsRead_sz, thMid]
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
    unfold nxOf; rw [hnl]; refine GroupLink.Steps.trans _ hlr ?_
    change GroupLink.Steps _ (({ y := nxOf M c p L.cap thMid, i := 0, acc := #[] } : MTh CTh M), Mm) _ _ _ _
    unfold nxOf; rw [hns]; exact hsr
  have hg2 := gth_resumed_none hth hok (lane_of_stop hth he (step_lane hstep))
  have hmem2 : MemOK V m0 tg (PView p2 shared) (writeN Mm ⟨asD, alD, ((oD : Int)).toNat⟩ bsRead bsRead.size) :=
    hmem_wr V Mm bsRead hbsRead_sz hmem fun i hi => by
      rw [getElem!_pos bsRead.data i (by simp [bsRead, hi])]
      simp only [bsRead, List.getElem_toArray, List.getElem_map, List.getElem_range, haddS]
      exact vbl V mf (hV.mono s1) Mm hmem i hi
  obtain ⟨_, k, x', M', W, R, hst, hW, hR, hB, hM, hun, hend⟩ := fol q hq hpc hob hnf _ _ hg2 hmem2 (F5 hw).2 hcont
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
      exact ⟨(hext q hq).1.worder _ ((F5 hw).1 i (by omega)), (hwm q hq _).1 (hwc_in V i (by omega))⟩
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
  · intro a ha; rw [hun a ha]
    exact hoff_wr Mm bsRead q.1.worder hbsRead_sz hw (hext q hq).1.worder a ha

theorem ex_fault_gen {pa p1 : Path} {d d2 : Dag} {why : String}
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

/-- `explore` ending in a fault after extending the path (e.g., reads during `memcpy`). -/
theorem ex_fault {pa p1 : Path} {d d2 : Dag} {why : String}
    (hs : d.Sub d2) (he : Ext pa p1) (hcond : p1.conds = pa.conds) (hwc : p1.wcond = pa.wcond)
    (hrc : ∀ V l, holds V (pa.rcond.getD l (.imm 0)) → holds V (p1.rcond.getD l (.imm 0))) :
    ExOK M c p L shared tg m0 stop pa d d2 #[pathFault p1 why] :=
  ex_fault_gen hs he hcond (fun _ _ _ _ hl => hwc.symm ▸ hl) (fun V _ _ => hrc V)

theorem memcpyRead_err {L : Launch} {shared : Std.HashMap Loc Arg} {init : Loc → DM Arg}
    {pa : Path} {th1 : STh} {asS alS oS n : Nat} {why : String} {d d' : Dag}
    (h : (memcpyRead L shared init pa th1 asS alS oS n).run d = .ok (.error why, d')) : d' = d := by
  unfold memcpyRead at h; dsimp only at h
  split at h
  · repeat (split at h; · exact (DM.pure_ok h).2)
    -- handle `unless` inside private branch
    first | exact (DM.pure_ok h).2 | (
      split at h; rotate_left; · exact (DM.throw_ok (DM.bind_ok h).choose_spec.choose_spec.1).elim
      repeat (split at h; · exact (DM.pure_ok h).2)
      cases (DM.pure_ok h).1)
  · split at h; rotate_left; · exact (DM.throw_ok (DM.bind_ok h).choose_spec.choose_spec.1).elim
    split at h; rotate_left; · exact (DM.throw_ok h).elim
    split at h; · exact (DM.pure_ok h).2
    obtain ⟨_, _, _, h⟩ := DM.bind_ok h; cases (DM.pure_ok h).1

theorem writeMemConst_err {L : Launch} {tag : String} {as al o n : Nat} {byteAt : Nat → Arg}
    {th : STh} {pa : Path} {why : String} {d d' : Dag}
    (h : (writeMemConst L tag as al o n byteAt th pa).run d = .ok (.error why, d')) : d' = d := by
  unfold writeMemConst at h; dsimp only at h
  split at h
  · split at h; · exact (DM.pure_ok h).2
    split at h; rotate_left; · exact (DM.throw_ok (DM.bind_ok h).choose_spec.choose_spec.1).elim
    split at h; · exact (DM.pure_ok h).2
    split at h; · exact (DM.pure_ok h).2
    cases (DM.pure_ok h).1
  · split at h; rotate_left; · exact (DM.throw_ok (DM.bind_ok h).choose_spec.choose_spec.1).elim
    split at h; · exact (DM.pure_ok h).2
    split at h; rotate_left; · exact (DM.throw_ok h).elim
    split at h; · exact (DM.pure_ok h).2
    cases (DM.pure_ok h).1

end Explore

section Matrix
variable {M : Type} [Inhabited M] {c : Code} {p : Eval.Prog} {L : Launch}
variable {init : Loc → DM Arg} {tg : Loc → Bool} {m0 : Loc → UInt8} {shared : Std.HashMap Loc Arg}

private theorem svsOK_rep_unset (V : Nat → PBV) :
    ∀ (k : Nat) (vs : List Val), vs.length = k → SVsOK V (List.replicate k SV.unset) vs
  | 0, [], _ => trivial
  | k + 1, _ :: vs, h => ⟨trivial, svsOK_rep_unset V k vs (by simp at h; omega)⟩
  | 0, _ :: _, h | k + 1, [], h => by simp at h

theorem sharedLoadElem_err {shared : Std.HashMap Loc Arg} {init : Loc → DM Arg}
    {as al S n : Nat} {decC : Array Arg → DM SV} {decS : (Nat → DM Arg) → Nat → DM SV}
    {off : Arg} {pa : Path} {why : String} {d d' : Dag}
    (h : (sharedLoadElem shared init as al S n decC decS off pa).run d = .ok (.error why, d')) : d = d' := by
  unfold sharedLoadElem at h; cases off <;> dsimp only at h
  all_goals
    repeat (split at h; · exact (DM.pure_ok h).2.symm)
    repeat (obtain ⟨_, _, _, h⟩ := DM.bind_ok h)
    cases (DM.pure_ok h).1

theorem sharedStoreBytes_err {shared : Std.HashMap Loc Arg} {init : Loc → DM Arg}
    {as al S n : Nat} {mkBytes : DM (Array Arg)} {off : Arg} {pa : Path} {why : String} {d d' : Dag}
    (h : (sharedStoreBytes shared init as al S n mkBytes off pa).run d = .ok (.error why, d')) : d = d' := by
  unfold sharedStoreBytes at h; cases off <;> dsimp only at h
  all_goals
    repeat (split at h; · exact (DM.pure_ok h).2.symm)
    repeat (obtain ⟨_, _, _, h⟩ := DM.bind_ok h)
    cases (DM.pure_ok h).1

theorem matLoadElem_err {shared : Std.HashMap Loc Arg} {init : Loc → DM Arg}
    {as al S n : Nat} {mk : Arg → DM SV} {off : Arg} {pa : Path} {why : String} {d d' : Dag}
    (h : (matLoadElem shared init as al S n mk off pa).run d = .ok (.error why, d')) : d = d' :=
  sharedLoadElem_err h

theorem matStoreElem_err {shared : Std.HashMap Loc Arg} {init : Loc → DM Arg}
    {as al S n : Nat} {ety : Ty} {v : SV} {off : Arg} {pa : Path} {why : String} {d d' : Dag}
    (h : (matStoreElem shared init as al S n ety v off pa).run d = .ok (.error why, d')) : d = d' :=
  sharedStoreBytes_err h

/-- Unified soundness of `sharedLoadElem` (constant or symbolic offset, scalar or composite). -/
theorem sharedLoadElem_ok (hinit : InitOK init tg m0)
    {pa pl : Path} {ty : Ty} {as al S n : Nat}
    {decC : Array Arg → DM SV} {decS : (Nat → DM Arg) → Nat → DM SV}
    {off : Arg} {sv : SV} {d d' : Dag}
    (hS : S ≤ 2 ^ 63) (hn0 : 0 < n) (hnsz : (Concrete.codec c.L c.ftz).size ty = n)
    (hdecC : ∀ (bl : List Arg) d0 sv0 d1, bl.length = n → (decC bl.toArray).run d0 = .ok (sv0, d1) →
      d0.Sub d1 ∧ ∀ V mf, d1.Cons V m0 mf → ∀ (o : Nat) (Mm : Loc → UInt8),
        (∀ i < n, (Mm ⟨as, al, o + i⟩).toNat = (bl.toArray[i]!.val V 8).toNat) →
        ∃ val, (Concrete.codec c.L c.ftz).dec ty
          ⟨((List.range n).map fun i => Mm ((⟨as, al, o⟩ : Loc).add i)).toArray⟩ = .ok val ∧ SVOK V sv0 val)
    (hdecS : ∀ (hitOf : Nat → DM Arg) (Hit : (Nat → PBV) → Nat → Prop) d0 sv0 d1,
      (∀ j d a d', (hitOf j).run d = .ok (a, d') → d.Sub d' ∧
        ∀ V m0 mf, d'.Cons V m0 mf → (holds V a ↔ Hit V j)) →
      (decS hitOf (S / n)).run d0 = .ok (sv0, d1) →
      d0.Sub d1 ∧ ∀ V mf, d1.Cons V m0 mf → ∀ Mm, MemOK V m0 tg (PView pa shared) Mm →
        ∀ j0 < S / n, Hit V j0 → (∀ j < j0, ¬ Hit V j) →
          ∃ val, (Concrete.codec c.L c.ftz).dec ty
            ⟨((List.range n).map fun i => Mm ((⟨as, al, j0 * n⟩ : Loc).add i)).toArray⟩ = .ok val ∧ SVOK V sv0 val)
    (hrun : (sharedLoadElem shared init as al S n decC decS off pa).run d = .ok (.ok (sv, pl), d')) :
    d.Sub d' ∧ Ext pa pl ∧
    pl.th = pa.th ∧ pl.conds = pa.conds ∧ pl.writes = pa.writes ∧
    pl.worder = pa.worder ∧ pl.wcond = pa.wcond ∧
    (∀ V mf, d'.Cons V m0 mf → ∀ l, holds V (pa.rcond.getD l (.imm 0)) → holds V (pl.rcond.getD l (.imm 0))) ∧
    ∀ V mf, d'.Cons V m0 mf → (∀ o ∈ pl.obls, holds V o.1) →
      ∀ Mm, MemOK V m0 tg (PView pa shared) Mm →
        ∃ (o0 : Nat) (val : Val), (off.val V 64).toInt = (o0 : Int) ∧ o0 + n ≤ S ∧
          (∀ i < n, ({ space := as, alloc := al, off := o0 + i } : Loc) ∈ pl.reads ∧
            holds V (pl.rcond.getD ⟨as, al, o0 + i⟩ (.imm 0))) ∧
          0 < n ∧ (Concrete.codec c.L c.ftz).size ty = n ∧
          (Concrete.codec c.L c.ftz).dec ty
            ⟨((List.range n).map fun i => Mm ((⟨as, al, o0⟩ : Loc).add i)).toArray⟩ = .ok val ∧
          SVOK V sv val := by
  unfold sharedLoadElem at hrun
  cases off with
  | imm o =>
    dsimp only at hrun
    split at hrun; · cases (DM.pure_ok hrun).1
    split at hrun; · cases (DM.pure_ok hrun).1
    rename_i ho63 hon
    obtain ⟨bl, d2, hbl, hrun⟩ := DM.bind_ok hrun
    obtain ⟨sv0, d3, hdec, hrun⟩ := DM.bind_ok hrun
    obtain ⟨hpair, rfl⟩ := DM.pure_ok hrun; cases hpair
    obtain ⟨sbl, hlen, vbl⟩ := readBytes_ok (obls' := pa.obls) hinit hbl
    obtain ⟨sd, vd⟩ := hdecC bl d2 sv d' hlen hdec
    let lsL := (Array.range n).map fun i => ({ space := as, alloc := al, off := o + i } : Loc)
    obtain ⟨hcr1, hcr2, hcr3, hcr4⟩ := addConstReads_spec lsL pa.reads pa.rcond
    refine ⟨sbl.trans sd, ⟨⟨#[], by simp⟩, fun _ h => h, fun _ h => h, hcr1, fun _ h => h, id⟩,
      rfl, rfl, rfl, rfl, rfl, fun V _ _ => hcr3 V, fun V mf hV _ Mm hm => ?_⟩
    obtain ⟨val, hdecV, hsv⟩ := vd V mf hV o Mm (vbl V mf (hV.mono sd) Mm hm)
    refine ⟨o, val, imm_toInt (by omega), by omega, fun i hi => ?_, hn0, hnsz, hdecV, hsv⟩
    have hmem_ls : ({ space := as, alloc := al, off := o + i } : Loc) ∈ lsL := by simp [lsL]; omega
    exact ⟨hcr2 _ hmem_ls, hcr4 V _ hmem_ls⟩
  | node nid =>
    dsimp only at hrun
    split at hrun; · cases (DM.pure_ok hrun).1
    rename_i hSn
    obtain ⟨⟨hitOf, more⟩, d3, hgen, hrun⟩ := DM.bind_ok hrun
    obtain ⟨sv0, d4, hdec, hrun⟩ := DM.bind_ok hrun
    obtain ⟨⟨r', rc'⟩, d5, hgr, hrun⟩ := DM.bind_ok hrun
    obtain ⟨hpair, rfl⟩ := DM.pure_ok hrun; cases hpair
    obtain ⟨Hit, sg, hh, hsel⟩ := gatherSel_ok (Nat.le_trans (Nat.div_mul_le_self S n) hS) hn0 (by omega) hgen
    obtain ⟨sd, vd⟩ := hdecS hitOf Hit d3 sv d4 hh hdec
    obtain ⟨sgr, hgr1, hgr2, hgr3⟩ := gatherReads_ok (m0 := m0) Hit hh hgr
    refine ⟨sg.trans (sd.trans sgr),
      ⟨⟨#[], by simp⟩, fun o h => Array.mem_append.mpr (.inl h), fun _ h => h, hgr1, fun _ h => h, id⟩,
      rfl, rfl, rfl, rfl, rfl, fun V mf hV => (hgr3 V mf hV).1, fun V mf hV hob Mm hm => ?_⟩
    obtain ⟨j0, hj0, hhit0, hlt0, hoff⟩ := hsel V m0 mf (hV.mono (sd.trans sgr))
      (fun o h => hob o (Array.mem_append.mpr (.inr h)))
    obtain ⟨val, hdecV, hsv⟩ := vd V mf (hV.mono sgr) Mm hm j0 hj0 hhit0 hlt0
    exact ⟨j0 * n, val, hoff, div_mul_succ_le hj0,
      fun i hi => ⟨hgr2 j0 hj0 i hi, (hgr3 V mf hV).2 j0 hj0 hhit0 i hi⟩, hn0, hnsz, hdecV, hsv⟩

/-- Soundness of one scalar shared load (`matLoadElem`, used by both `.load` and `simdgroup_matrix_8x8_load`). -/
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
  have ⟨hn0, hnsz⟩ : 0 < n ∧ (Concrete.codec c.L c.ftz).size ety = n := by
    unfold scalarOf at hsc; split at hsc
    · split at hsc; rotate_left; · cases hsc
      rename_i hokw; simp only [okW, Bool.and_eq_true, decide_eq_true_eq] at hokw
      simp only [Option.some.injEq, Prod.mk.injEq] at hsc; obtain ⟨rfl, _⟩ := hsc
      exact ⟨by omega, GroupLink.size_int c.L _⟩
    · split at hsc; · cases hsc
      rename_i k hkd; simp only [Option.some.injEq, Prod.mk.injEq] at hsc; obtain ⟨rfl, _⟩ := hsc
      exact ⟨by cases k <;> simp_all [FKind.bits], GroupLink.size_float c.L k⟩
    · cases hsc
  exact sharedLoadElem_ok (c := c) hinit hS hn0 hnsz
    (fun bl d0 sv0 d1 hlen hdec => by
      obtain ⟨v0, d2, hcat, hmk⟩ := DM.bind_ok hdec
      obtain ⟨s1, v1⟩ := concatBytes_val (by simp [hlen]; exact hn0) hcat
      obtain ⟨_, _, smk, vmk⟩ := load_dec c.L c.ftz hsc hmk
      refine ⟨s1.trans smk, fun V mf hV o Mm hMm => vmk V m0 mf hV _ (by simp [ByteArray.size]) ?_⟩
      have hcatV := v1 V m0 mf (hV.mono smk)
      have hsz : bl.toArray.size = n := by simp [hlen]
      rw [hsz, List.toList_toArray] at hcatV
      rw [leNat_read, hcatV]; congr 1
      apply List.ext_getElem (by simp [vals8, hlen])
      intro i h1 h2; simp only [vals8, List.getElem_map, List.getElem_range]
      have hi : i < n := by simp at h1; exact h1
      simpa [Loc.add, getElem!_pos bl.toArray i (by simp [hlen, hi])] using hMm i hi)
    (fun hitOf Hit d0 sv0 d1 hh hdec => by
      obtain ⟨acc, d2, hacc, hmk⟩ := DM.bind_ok hdec
      obtain ⟨_, _, smk, vmk⟩ := load_dec c.L c.ftz hsc hmk
      obtain ⟨sacc, hq, hv⟩ := gather_val (w := 8 * n) (m0 := m0) Hit
        (fun V j => BitVec.ofNat (8 * n) (leL ((List.range n).map fun i => cb V m0 (PView pa shared) ⟨as, al, j * n + i⟩)))
        (fun j => ∀ i < n, PView pa shared ⟨as, al, j * n + i⟩ = none → tg ⟨as, al, j * n + i⟩ = false)
        (fun j d a d' e => let r := hh j d a d' e; ⟨r.1, fun V mf hc => r.2 V m0 mf hc⟩)
        (fun j d a d' _ e => wordJ_val (loc := fun i => ⟨as, al, j * n + i⟩) hinit hn0 e) hacc
      refine ⟨sacc.trans smk, fun V mf hV Mm hm j0 hj0 hhit0 hlt0 => vmk V m0 mf hV _ (by simp [ByteArray.size]) ?_⟩
      have hle_eq : leL ((List.range n).map fun i => cb V m0 (PView pa shared) ⟨as, al, j0 * n + i⟩) =
          leL ((List.range n).map fun i => (Mm ((⟨as, al, j0 * n⟩ : Loc).add i)).toNat) := by
        congr 1; apply List.map_congr_left; intro i hi
        exact (memOK_cb hm (hq j0 hj0 i (List.mem_range.mp hi))).symm
      have hlt_pow : leL ((List.range n).map fun i => cb V m0 (PView pa shared) ⟨as, al, j0 * n + i⟩) < 2 ^ (8 * n) := by
        simpa using leL_lt ((List.range n).map fun i => cb V m0 (PView pa shared) ⟨as, al, j0 * n + i⟩)
          (by simp only [List.mem_map]; rintro _ ⟨i, -, rfl⟩; exact cb_lt _ _ _ _)
      rw [leNat_read, hv V mf (hV.mono smk) j0 hj0 hhit0 hlt0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_pow, hle_eq])
    hrun

/-- Soundness of one composite shared load (`sharedLoadElem` with `decodeBytes`). -/
theorem sharedLoadComp_ok (hinit : InitOK init tg m0)
    {pa pl : Path} {ty : Ty} {as al S n : Nat} {off : Arg} {sv : SV} {d d' : Dag}
    (hS : S ≤ 2 ^ 63) (hcsz : codecSize c.L ty = some n)
    (hrun : (sharedLoadElem shared init as al S n (decodeBytes c.L ty)
      (fun hitOf cnt => do
        let bs ← gatherBytes (fun off => pa.byte shared init { space := as, alloc := al, off }) n cnt hitOf
        decodeBytes c.L ty bs) off pa).run d = .ok (.ok (sv, pl), d')) :
    d.Sub d' ∧ Ext pa pl ∧
    pl.th = pa.th ∧ pl.conds = pa.conds ∧ pl.writes = pa.writes ∧
    pl.worder = pa.worder ∧ pl.wcond = pa.wcond ∧
    (∀ V mf, d'.Cons V m0 mf → ∀ l, holds V (pa.rcond.getD l (.imm 0)) → holds V (pl.rcond.getD l (.imm 0))) ∧
    ∀ V mf, d'.Cons V m0 mf → (∀ o ∈ pl.obls, holds V o.1) →
      ∀ Mm, MemOK V m0 tg (PView pa shared) Mm →
        ∃ (o0 : Nat) (val : Val), (off.val V 64).toInt = (o0 : Int) ∧ o0 + n ≤ S ∧
          (∀ i < n, ({ space := as, alloc := al, off := o0 + i } : Loc) ∈ pl.reads ∧
            holds V (pl.rcond.getD ⟨as, al, o0 + i⟩ (.imm 0))) ∧
          0 < n ∧ (Concrete.codec c.L c.ftz).size ty = n ∧
          (Concrete.codec c.L c.ftz).dec ty
            ⟨((List.range n).map fun i => Mm ((⟨as, al, o0⟩ : Loc).add i)).toArray⟩ = .ok val ∧
          SVOK V sv val := by
  obtain ⟨hn0, -, hnsz⟩ := codecSize_ok c.L c.ftz hcsz
  exact sharedLoadElem_ok (c := c) hinit hS hn0 hnsz
    (fun bl d0 sv0 d1 hlen hdec => by
      obtain ⟨sdec, vdec⟩ := decodeBytes_ok_codec c.L c.ftz (by rw [List.size_toArray, hlen, hnsz]) hdec
      refine ⟨sdec, fun V mf hV o Mm hMm => vdec V m0 mf hV _ (by simp [ByteArray.size, hlen]) fun i hi => ?_⟩
      have hi' : i < n := by simp [hlen] at hi; exact hi
      rw [ByteArray.get!, getElem!_pos _ i (by simp [hi']), List.getElem_toArray, List.getElem_map, List.getElem_range]
      exact hMm i hi')
    (fun hitOf Hit d0 sv0 d1 hh hdec => by
      obtain ⟨bs, d2, hgb, hdec⟩ := DM.bind_ok hdec
      obtain ⟨hbsz, sgb, vgb⟩ := gatherBytes_ok (α := Loc → UInt8) (m0 := m0) Hit
        (fun Mm V => MemOK V m0 tg (PView pa shared) Mm) (fun Mm _ off => (Mm ⟨as, al, off⟩).toNat)
        (fun j d a' d' e => let r := hh j d a' d' e; ⟨r.1, fun V mf hc => r.2 V m0 mf hc⟩)
        (fun off dd a' dd' e => let ⟨sb, vb⟩ := byte_val hinit e; ⟨sb, fun V mf hc Mm hm => (vb V mf hc Mm hm).symm⟩) hgb
      obtain ⟨sdec, vdec⟩ := decodeBytes_ok_codec c.L c.ftz (by rw [hbsz, hnsz]) hdec
      refine ⟨sgb.trans sdec, fun V mf hV Mm hm j0 hj0 hhit0 hlt0 =>
        vdec V m0 mf hV _ (by simp [ByteArray.size, hbsz]) fun i hi => ?_⟩
      have hi' : i < n := by omega
      rw [ByteArray.get!, getElem!_pos _ i (by simp [hi']), List.getElem_toArray, List.getElem_map, List.getElem_range]
      exact (vgb V mf (hV.mono sdec) Mm hm j0 hj0 hhit0 hlt0 i hi').symm)
    hrun

/-- Unified soundness of `sharedStoreBytes` (constant or scatter, scalar or composite). -/
theorem sharedStoreBytes_ok (hinit : InitOK init tg m0)
    {pa ps : Path} {ty : Ty} {sv : SV} {as al S n : Nat}
    {mkBytes : DM (Array Arg)} {off : Arg} {d d' : Dag}
    (hS : S ≤ 2 ^ 63)
    (hmk : ∀ d0 bs d1, mkBytes.run d0 = .ok (bs, d1) →
      0 < n ∧ d0.Sub d1 ∧ ∀ V mf, d1.Cons V m0 mf → ∀ vc, SVOK V sv vc →
        ∃ bsC, (Concrete.codec c.L c.ftz).enc ty vc = .ok bsC ∧ bsC.size = n ∧
          bsC.size ≤ (Concrete.codec c.L c.ftz).size ty ∧
          ∀ i < n, (bsC.data[i]!).toNat = (bs[i]!.val V 8).toNat)
    (hrun : (sharedStoreBytes shared init as al S n mkBytes off pa).run d = .ok (.ok ps, d')) :
    d.Sub d' ∧ Ext pa ps ∧
    ps.th = pa.th ∧ ps.conds = pa.conds ∧ ps.reads = pa.reads ∧
    ps.rcond = pa.rcond ∧ ps.regions = pa.regions ∧
    (∀ V mf, d'.Cons V m0 mf → ∀ l, holds V (pa.wcond.getD l (.imm 0)) → holds V (ps.wcond.getD l (.imm 0))) ∧
    ∀ V mf, d'.Cons V m0 mf → (∀ o ∈ ps.obls, holds V o.1) →
      ∀ vc, SVOK V sv vc → ∀ Mm, MemOK V m0 tg (PView pa shared) Mm → WInv pa →
        ∃ (o0 : Nat) (bsC : ByteArray), (off.val V 64).toInt = (o0 : Int) ∧ o0 + n ≤ S ∧
          0 < bsC.size ∧ bsC.size = n ∧
          (Concrete.codec c.L c.ftz).enc ty vc = .ok bsC ∧
          bsC.size ≤ (Concrete.codec c.L c.ftz).size ty ∧
          (∀ i < n, ({ space := as, alloc := al, off := o0 + i } : Loc) ∈ ps.worder ∧
            holds V (ps.wcond.getD ⟨as, al, o0 + i⟩ (.imm 0))) ∧
          MemOK V m0 tg (PView ps shared) (writeN Mm ⟨as, al, o0⟩ bsC bsC.size) ∧
          (∀ a, a ∉ ps.worder → writeN Mm ⟨as, al, o0⟩ bsC bsC.size a = Mm a) := by
  unfold sharedStoreBytes at hrun
  cases off with
  | imm o =>
    dsimp only at hrun
    split at hrun; · cases (DM.pure_ok hrun).1
    split at hrun; · cases (DM.pure_ok hrun).1
    rename_i ho63 hon
    obtain ⟨bs, d2, hbs, hrun⟩ := DM.bind_ok hrun
    obtain ⟨hpair, rfl⟩ := DM.pure_ok hrun; cases hpair
    obtain ⟨hn0, s2, v2⟩ := hmk d bs d' hbs
    obtain ⟨⟨F3, F5⟩, hwc_step, hwc_in, hmem_wr, hoff_wr⟩ :=
      writeConstShared_writeN_ok pa (fun i => bs[i]!) as al o n shared tg m0
    refine ⟨s2, ⟨⟨#[], by simp [writeConstShared]⟩, fun _ h => h, F3, fun _ h => h, fun _ h => h, fun hw => (F5 hw).2⟩,
      rfl, rfl, rfl, rfl, rfl, fun V _ _ => hwc_step V, fun V mf hV _ vc hvc Mm hmem hw => ?_⟩
    obtain ⟨bsC, henc, hsize, hsz, hbyte⟩ := v2 V mf hV vc hvc
    exact ⟨o, bsC, imm_toInt (by omega), by omega, by omega, hsize, henc, hsz,
      fun i hi => ⟨(F5 hw).1 i hi, hwc_in V i hi⟩,
      hmem_wr V Mm bsC hsize hmem hbyte, hoff_wr Mm bsC _ hsize hw (fun _ h => h)⟩
  | node nid =>
    dsimp only at hrun
    split at hrun; · cases (DM.pure_ok hrun).1
    rename_i hSn
    obtain ⟨bs, d2, hbs, hrun⟩ := DM.bind_ok hrun
    obtain ⟨⟨hitOf, more⟩, d3, hgen, hrun⟩ := DM.bind_ok hrun
    obtain ⟨⟨w, wo, wc⟩, d4, hscat, hrun⟩ := DM.bind_ok hrun
    obtain ⟨hpair, rfl⟩ := DM.pure_ok hrun; cases hpair
    obtain ⟨hn0, s2, v2⟩ := hmk d bs d2 hbs
    obtain ⟨Hit, sg, hh, hsel⟩ := selOf_ok (Nat.le_trans (Nat.div_mul_le_self S n) hS) hn0 (by omega) hgen
    obtain ⟨s4, eS, hwc, hsem⟩ := scatterStore_mem_ok (c := c) hinit Hit sg
      (fun V mf hV xv hxv => ⟨hn0, v2 V mf hV xv hxv⟩) hh (fun V mf hc hob => hsel V m0 mf hc hob) hscat
    exact ⟨s2.trans (sg.trans s4), eS, rfl, rfl, rfl, rfl, rfl, hwc, hsem⟩

/-- Soundness of one scalar element store (`matStoreElem`, used by both `.store` and `simdgroup_matrix_8x8_store`). -/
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
          (∀ a, a ∉ ps.worder → writeN Mm ⟨as, al, o0⟩ bsC bsC.size a = Mm a) :=
  sharedStoreBytes_ok (c := c) hinit hS
    (fun _ _ _ hbs => by
      obtain ⟨_, _, hty, hby⟩ := storeBytes_ok hsc hbs
      obtain ⟨hbsz, s2, vbs⟩ := bytesOf_val hby
      have hn0 : 0 < n := by rcases hty with ⟨_, _, _, _, _, _, rfl⟩ | ⟨k, _, _, _, _, rfl⟩; omega; cases k <;> simp [FKind.bits]
      exact ⟨hn0, s2, fun V mf hV vc hvc => (store_enc c.L c.ftz hty hbsz (fun i hi => vbs V m0 mf hV i hi) hvc).2⟩)
    hrun

private theorem mload_step_ok {ety : Ty} {vn line n fuel : Nat} {l : Loc} {ls : List Loc}
    {acc : Array Val} {th thCur : CTh} {val : Val} {Mm : Loc → UInt8}
    (hf : 0 < fuel) (hn0 : 0 < n) (hnsz : (Concrete.codec c.L c.ftz).size ety = n)
    (hspin : thCur.spinning = false) (hstg : thCur.stage = .mload ety vn line (l :: ls) acc)
    (hdec : (Concrete.codec c.L c.ftz).dec ety
      ⟨((List.range n).map fun i => Mm (l.add i)).toArray⟩ = .ok val)
    (hnx : nxOf M c p L.cap th =
      GroupEval.next.go (M := M) (Concrete.ops c.L c.ftz) (Concrete.codec c.L c.ftz)
        L.cap { p with yieldShared := true } fuel thCur) :
    GroupLink.Steps (Phases.proj (kstep (nxOf M c p L.cap)))
      (⟨nxOf M c p L.cap th, 0, #[]⟩, Mm) n
      (⟨nxOf M c p L.cap { thCur with stage := .mload ety vn line ls (acc.push val) }, 0, #[]⟩, Mm)
      (fun _ => False) (fun a => ∃ i < n, a = l.add i) := by
  have hgo := GroupLink.go_mload_cons (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz)
    L.cap hspin hstg (fuel - 1)
  rw [show fuel - 1 + 1 = fuel by omega] at hgo
  have hlr := GroupLink.load_run (nxOf M c p L.cap) (n := (Concrete.codec c.L c.ftz).size ety)
    (by omega) l line thCur
    (fun th bs =>
      let th := GroupEval.got (Concrete.codec c.L c.ftz) th line ((Concrete.codec c.L c.ftz).size ety) bs
      match (Concrete.codec c.L c.ftz).dec ety bs with
      | .ok v => { th with stage := .mload ety vn line ls (acc.push v) }
      | .error f => GroupEval.failed th f line) Mm
  have hu : (Concrete.codec c.L c.ftz).uninit n
      ⟨((List.range n).map fun i => Mm (l.add i)).toArray⟩ = false :=
    GroupLink.uninit_eq c.L c.ftz (by simp [ByteArray.size])
  have hgot : GroupEval.got (Concrete.codec c.L c.ftz) thCur line n
      ⟨((List.range n).map fun i => Mm (l.add i)).toArray⟩ = thCur := by simp [GroupEval.got, hu]
  rw [hnx, hgo]
  rw [hnsz] at hlr ⊢
  rw [hgot, hdec] at hlr
  exact hlr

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
    (has : 0 < as) (has3 : as ≤ 3) (_hvn : 2 ≤ vn)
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
  have e0 : Ext pa { pa with obls := obls' } := Ext.of_obls hobl0
  let rv := SV.vec (v0 :: v1 :: List.replicate (vn - 2) .unset)
  let pl : Path := { p'' with th := { th1 with regs := th1.regs.setIfInBounds dst rv } }
  have e3 : Ext p'' pl := Ext.of_obls fun _ h => h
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
  have hview1 : PView p' shared = PView pa shared := by funext l; simp [PView, hwr1]
  have hview2 : PView pl shared = PView pa shared := by funext l; simp [PView, pl, hwr2, hwr1]
  obtain ⟨o0, val0, hoff0, ho0S, hrd0, hn0, hnsz0, hdec0, hsv0⟩ :=
    hsem0 V mf (hV.mono (s1.trans sEnd)) hob_p' Mm hmem
  obtain ⟨o1, val1, hoff1, ho1S, hrd1, _, _, hdec1, hsv1⟩ :=
    hsem1 V mf (hV.mono sEnd) hob_p'' Mm (hview1 ▸ hmem)
  have hpo0_eq : po + d0 = (o0 : Int) := hpo0.trans hoff0
  have hpo1_eq : po + d1' = (o1 : Int) := hpo1.trans hoff1
  have hpo0_nn : 0 ≤ po + d0 := by omega
  have hpo1_nn : 0 ≤ po + d1' := by omega
  have htoNat0 : (po + d0).toNat = o0 := by omega
  have htoNat1 : (po + d1').toNat = o1 := by omega
  let l0 : Loc := ⟨as, al, o0⟩; let l1 : Loc := ⟨as, al, o1⟩
  let thM2 : CTh := { th with t := t', pm := th.pm, stage := .mload ety vn line [l0, l1] #[] }
  let thM1 : CTh := { th with t := t', pm := th.pm, stage := .mload ety vn line [l1] #[val0] }
  let thM0 : CTh := { th with t := t', pm := th.pm, stage := .mload ety vn line [] #[val0, val1] }
  let valVec : Val := .vec (#[val0, val1] ++ Array.replicate (vn - 2) (.undef ety))
  let thRes : CTh := GroupEval.resumed { th with t := t', pm := th.pm } (some valVec)
  have hgo2 : ∀ k, GroupEval.next.go (M := M) (Concrete.ops c.L c.ftz) (Concrete.codec c.L c.ftz)
      L.cap { p with yieldShared := true } (k + 1) th =
      GroupEval.next.go (M := M) (Concrete.ops c.L c.ftz) (Concrete.codec c.L c.ftz)
      L.cap { p with yieldShared := true } k thM2 := fun k => by
    simpa only [thM2, l0, l1, htoNat0, htoNat1] using
      GroupLink.go_matLoad (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz)
        L.cap hth.stage hth.spin hth.cap hlt he hnl hml hvs0 hmat has has3 hpo0_nn hpo1_nn k
  have hsvVec : SVOK V rv valVec := by
    simp only [rv, valVec, SVOK, Array.toList_append, Array.toList_replicate]
    exact ⟨hsv0, hsv1, svsOK_rep_unset V (vn - 2) _ (by simp)⟩
  have hgRes : GThOK V pl.th thRes :=
    gth_resumed_some hth hok hpend hsvVec (lane_of_stop hth he (step_lane hstep))
  have hw2 : WInv pl := by unfold WInv; simp only [pl, hwo2, hwo1, hwr2, hwr1]; exact hw
  obtain ⟨hgoRes, k, x', M', W, R, hst, hW, hR, hB, hM, hun, hend⟩ :=
    fol q hq hpc hob hnf thRes Mm hgRes (hview2 ▸ hmem) hw2 hcont
  have hts_res : thRes.t.steps = th.t.steps + 1 := by
    simp only [thRes, GroupEval.resumed, resume_some]; exact GroupLink.steps_of_stop he
  have hnx0 : nxOf M c p L.cap thM0 = nxOf M c p L.cap thRes := by
    unfold nxOf GroupEval.next
    rw [GroupLink.go_mload_nil (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz)
      L.cap hth.spin (th := thM0) rfl L.cap]
    exact hgoRes L.cap (by omega)
  have hstep0 := mload_step_ok (M := M) (c := c) (p := p) (L := L) (th := th) (thCur := thM2)
    hcap hn0 hnsz0 hth.spin rfl (by simpa [l0] using hdec0) (by unfold nxOf GroupEval.next; exact hgo2 L.cap)
  have hstep1 := mload_step_ok (M := M) (c := c) (p := p) (L := L) (th := thM1) (thCur := thM1)
    (Nat.succ_pos L.cap) hn0 hnsz0 hth.spin rfl (by simpa [l1] using hdec1) rfl
  have hstep1' : GroupLink.Steps (Phases.proj (kstep (nxOf M c p L.cap)))
      (⟨nxOf M c p L.cap thM1, 0, #[]⟩, Mm) n (⟨nxOf M c p L.cap thRes, 0, #[]⟩, Mm)
      (fun _ => False) (fun a => ∃ i < n, a = l1.add i) := by
    rw [← hnx0]; exact hstep1
  have hadd0 : ∀ i, l0.add i = ⟨as, al, o0 + i⟩ := fun _ => by simp [l0, Loc.add]
  have hadd1 : ∀ i, l1.add i = ⟨as, al, o1 + i⟩ := fun _ => by simp [l1, Loc.add]
  refine ⟨fun f hf => ?_, n + (n + k), x', M',
    fun a => False ∨ (False ∨ W a),
    fun a => (∃ i < n, a = l0.add i) ∨ ((∃ i < n, a = l1.add i) ∨ R a),
    GroupLink.Steps.trans _ hstep0 (GroupLink.Steps.trans _ hstep1' hst),
    ?_, ?_, ?_, hM, hun, hend⟩
  · cases f with
    | zero => omega
    | succ f1 =>
      cases f1 with
      | zero => omega
      | succ f2 =>
        dsimp only [yprog]
        have hgo1 := GroupLink.go_mload_cons (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz)
          L.cap (th := thM2) hth.spin rfl
        have hgo1_cap := hgo1 (L.cap - 1); rw [show L.cap - 1 + 1 = L.cap by omega] at hgo1_cap
        rw [hgo2 (f2 + 1), hgo1 f2]; unfold nxOf GroupEval.next; rw [hgo2 L.cap, hgo1_cap]
  · rintro a (h | h | h); exact h.elim; exact h.elim; exact hW a h
  · rintro a (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | h)
    · rw [hadd0]; obtain ⟨hr, hrc⟩ := hrd0 i hi
      exact .inl ⟨(hext q hq).1.reads _ (e3.reads _ (e2.reads _ hr)), (hwm q hq _).2 (hrc2 V mf (hV.mono sEnd) _ hrc)⟩
    · rw [hadd1]; obtain ⟨hr, hrc⟩ := hrd1 i hi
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
