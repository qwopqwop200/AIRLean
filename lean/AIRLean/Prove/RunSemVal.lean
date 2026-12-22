import AIRLean.Prove.RunSemAux
import AIRLean.Prove.GroupLink

/-!
# Helpers for `RunSem`: values of the byte operations of a prove run

Runs of `DM` computations taken apart (`DM.bind_ok`, ...), and the values of the nodes that
`concatBytes`, `bytesOf`, `chain` and the gather's `ite` chain build.
-/

namespace AIRLean.Prove
open AIRLean.Symb AIRLean.IR AIRLean.Sem AIRLean.Sem.Eval

/-! ## Runs of `DM` computations -/

section DMRun
variable {α β : Type}

theorem DM.bind_ok {m : DM α} {f : α → DM β} {d d'' : Dag} {b : β}
    (h : (m >>= f).run d = .ok (b, d'')) :
    ∃ a d', m.run d = .ok (a, d') ∧ (f a).run d' = .ok (b, d'') := by
  simp only [StateT.run, bind, StateT.bind, Except.bind] at h
  split at h
  · cases h
  · rename_i r hr
    exact ⟨r.1, r.2, hr, h⟩

theorem DM.pure_ok {a b : α} {d d' : Dag} (h : (pure a : DM α).run d = .ok (b, d')) :
    b = a ∧ d' = d := by
  simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

theorem DM.throw_ok {e : String} {b : α} {d d' : Dag} (h : (throw e : DM α).run d = .ok (b, d')) :
    False := by
  simp only [StateT.run, throw, throwThe, MonadExceptOf.throw, StateT.lift, bind,
    Except.bind, Except.error] at h
  cases h

theorem DM.dm_ok {f : Dag → Dag × Arg} {a : Arg} {d d' : Dag} (h : (dm f).run d = .ok (a, d')) :
    f d = (d', a) := by
  simp only [dm, StateT.run, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure,
    Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

theorem DM.get_ok {a d d' : Dag} (h : (get : DM Dag).run d = .ok (a, d')) : a = d ∧ d' = d := by
  simp only [StateT.run, get, getThe, MonadState.get, MonadStateOf.get, StateT.get, pure,
    Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

/-- A `foldlM` over `l0` whose every step extends the DAG and keeps an invariant `P` (of the
elements done and the accumulator) relative to the DAG. -/
theorem DM.foldlM_ok {γ : Type} {f : β → γ → DM β} (l0 : List γ) (P : List γ → β → Dag → Prop)
    (hf : ∀ xs x rest b d b' d', xs ++ x :: rest = l0 → P xs b d → (f b x).run d = .ok (b', d') →
      d.Sub d' ∧ P (xs ++ [x]) b' d') :
    ∀ (l xs : List γ) (b : β) (d : Dag) (r : β) (d' : Dag), xs ++ l = l0 → P xs b d →
      (l.foldlM f b).run d = .ok (r, d') → d.Sub d' ∧ P (xs ++ l) r d'
  | [], xs, b, d, r, d', _, hp, h => by
    simp only [List.foldlM_nil] at h
    obtain ⟨rfl, rfl⟩ := DM.pure_ok h
    exact ⟨Dag.Sub.refl _, by simpa using hp⟩
  | x :: l, xs, b, d, r, d', hl, hp, h => by
    simp only [List.foldlM_cons] at h
    obtain ⟨b1, d1, h1, h2⟩ := DM.bind_ok h
    obtain ⟨s1, p1⟩ := hf xs x l b d b1 d1 hl hp h1
    obtain ⟨s2, p2⟩ := DM.foldlM_ok l0 P hf l (xs ++ [x]) b1 d1 r d' (by simpa using hl) p1 h2
    exact ⟨s1.trans s2, by simpa using p2⟩

theorem range_elem {xs rest : List Nat} {x n : Nat} (h : xs ++ x :: rest = List.range n) :
    x = xs.length := by
  have hl : xs.length < (List.range n).length := by rw [← h]; simp
  have := congrArg (fun l => l[xs.length]?) h
  simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
    List.getElem?_range (by simpa using hl), Option.some.injEq] at this
  exact this

/-- `mapM` whose every call extends the DAG and gives a result with `P` (under every later
consistent DAG). -/
theorem DM.mapM_ok {γ : Type} {f : γ → DM β} (P : γ → β → Dag → Prop)
    (hf : ∀ x d b d', (f x).run d = .ok (b, d') → d.Sub d' ∧ P x b d')
    (hmono : ∀ x b d d', P x b d → d.Sub d' → P x b d') :
    ∀ (l : List γ) (d : Dag) (r : List β) (d' : Dag), (l.mapM f).run d = .ok (r, d') →
      d.Sub d' ∧ r.length = l.length ∧ ∀ i (h1 : i < r.length) (h2 : i < l.length), P l[i] r[i] d'
  | [], d, r, d', h => by
    simp only [List.mapM_nil] at h
    obtain ⟨rfl, rfl⟩ := DM.pure_ok h
    exact ⟨Dag.Sub.refl _, rfl, fun i h1 => absurd h1 (by simp)⟩
  | x :: l, d, r, d', h => by
    simp only [List.mapM_cons] at h
    obtain ⟨b1, d1, h1, h2⟩ := DM.bind_ok h
    obtain ⟨bs, d2, h3, h4⟩ := DM.bind_ok h2
    obtain ⟨rfl, rfl⟩ := DM.pure_ok h4
    obtain ⟨s1, p1⟩ := hf x d b1 d1 h1
    obtain ⟨s2, hl, p2⟩ := DM.mapM_ok P hf hmono l d1 bs _ h3
    refine ⟨s1.trans s2, by simp [hl], fun i h1 h2 => ?_⟩
    cases i with
    | zero => exact hmono _ _ _ _ p1 s2
    | succ i => exact p2 i (by simpa using h1) (by simpa using h2)

end DMRun

/-! ## Little-endian values -/

/-- The little-endian number of byte values (least significant first). -/
def leL : List Nat → Nat
  | [] => 0
  | b :: bs => b + 256 * leL bs

theorem leL_append (xs : List Nat) (b : Nat) : leL (xs ++ [b]) = leL xs + b * 256 ^ xs.length := by
  induction xs with
  | nil => simp [leL]
  | cons x xs ih =>
    simp only [List.cons_append, leL, ih, List.length_cons, Nat.pow_succ]
    rw [Nat.mul_add, ← Nat.add_assoc, Nat.mul_comm (256 ^ _) 256, Nat.mul_left_comm]

/-- The byte values of operands. -/
def vals8 (V : Nat → PBV) (bs : List Arg) : List Nat := bs.map fun a => (a.val V 8).toNat

theorem pack_byte {k h L : Nat} (hh : h < 2 ^ 8) (hL : L < 2 ^ (8 * (k + 1))) :
    (h * 2 ^ (8 * (k + 1)) + L) % 2 ^ (8 * (k + 2)) = L + h * 256 ^ (k + 1) := by
  have e1 : (256 : Nat) ^ (k + 1) = 2 ^ (8 * (k + 1)) := by rw [Nat.pow_mul]
  have e2 : (2 : Nat) ^ (8 * (k + 2)) = 2 ^ (8 * (k + 1)) * 256 := by
    rw [show 8 * (k + 2) = 8 * (k + 1) + 8 by omega, Nat.pow_add]
  rw [e1, e2, Nat.mod_eq_of_lt, Nat.add_comm]
  have : (h + 1) * 2 ^ (8 * (k + 1)) ≤ 256 * 2 ^ (8 * (k + 1)) :=
    Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul, Nat.one_mul] at this
  rw [Nat.mul_comm (2 ^ _) 256]; omega

theorem concatBytes_aux (bs : Array Arg) : ∀ k, k + 1 ≤ bs.size → ∀ d r d',
    ((List.range k).foldlM (fun acc i => dm (·.concat 8 (8 * (i + 2)) bs[i + 1]! acc)) bs[0]!).run d
      = .ok (r, d') →
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf →
      (r.val V (8 * (k + 1))).toNat = leL (vals8 V (bs.toList.take (k + 1)))
  | 0, hk, d, r, d', h => by
    simp only [List.range_zero, List.foldlM_nil] at h
    obtain ⟨rfl, rfl⟩ := DM.pure_ok h
    refine ⟨Dag.Sub.refl _, fun V m0 mf _ => ?_⟩
    have : bs.toList.take 1 = [bs[0]!] := by
      rcases bs with ⟨l⟩
      cases l with
      | nil => simp at hk
      | cons a l => simp
    rw [this]; simp [vals8, leL]
  | k + 1, hk, d, r, d', h => by
    rw [List.range_succ, List.foldlM_append] at h
    obtain ⟨b, d1, h1, h2⟩ := DM.bind_ok h
    simp only [List.foldlM_cons, List.foldlM_nil] at h2
    obtain ⟨r', d2, h3, h4⟩ := DM.bind_ok h2
    obtain ⟨rfl, rfl⟩ := DM.pure_ok h4
    obtain ⟨s1, v1⟩ := concatBytes_aux bs k (by omega) d b d1 h1
    obtain ⟨s2, v2⟩ := concat_val (DM.dm_ok h3)
    refine ⟨s1.trans s2, fun V m0 mf hc => ?_⟩
    have e1 := v1 V m0 mf (hc.mono s2)
    have e2 := v2 V m0 mf hc
    have hw : 8 * (k + 2) - 8 = 8 * (k + 1) := by omega
    rw [hw] at e2
    have hb : bs.toList[k + 1]? = some bs[k + 1]! := by
      simp [getElem!_pos bs (k + 1) (by omega)]
    have ht : bs.toList.take (k + 1 + 1) = bs.toList.take (k + 1) ++ [bs[k + 1]!] := by
      rw [List.take_add_one, hb]; rfl
    have hl : (bs.toList.take (k + 1)).length = k + 1 := by simp; omega
    rw [ht, vals8, List.map_append]
    simp only [List.map_cons, List.map_nil]
    rw [leL_append, List.length_map, hl]
    rw [← vals8, ← e1]
    show (r.val V (8 * (k + 2))).toNat = _
    rw [e2, BitVec.toNat_setWidth, BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt
      (BitVec.isLt _), Nat.shiftLeft_eq]
    exact pack_byte (BitVec.isLt _) (BitVec.isLt _)

theorem concatBytes_val {bs : Array Arg} (hn : 0 < bs.size) {d d' : Dag} {r : Arg}
    (h : (concatBytes bs).run d = .ok (r, d')) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf →
      (r.val V (8 * bs.size)).toNat = leL (vals8 V bs.toList) := by
  obtain ⟨s, v⟩ := concatBytes_aux bs (bs.size - 1) (by omega) d r d' h
  refine ⟨s, fun V m0 mf hc => ?_⟩
  have := v V m0 mf hc
  rwa [show bs.size - 1 + 1 = bs.size by omega, List.take_of_length_le (by simp)] at this

theorem bytesOf_val {aw n : Nat} {x : Arg} {d d' : Dag} {bs : Array Arg}
    (h : (bytesOf aw n x).run d = .ok (bs, d')) :
    bs.size = n ∧ d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf → ∀ i (hi : i < bs.size),
      (bs[i].val V 8).toNat = (x.val V aw).toNat >>> (8 * i) % 2 ^ 8 := by
  unfold bytesOf at h
  dsimp only at h
  have key : ∀ z d1, d.Sub d1 → (∀ V m0 mf, d1.Cons V m0 mf →
      (z.val V (max aw (8 * n))).toNat = (x.val V aw).toNat) →
      ((List.range n).mapM (fun i => dm fun y => y.extract (max aw (8 * n)) (8 * i) 8 z) >>=
        fun l => pure l.toArray).run d1 = .ok (bs, d') →
      bs.size = n ∧ d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf → ∀ i (hi : i < bs.size),
        (bs[i].val V 8).toNat = (x.val V aw).toNat >>> (8 * i) % 2 ^ 8 := by
    intro z d1 s1 v1 h2
    obtain ⟨l, d2, h3, h4⟩ := DM.bind_ok h2
    obtain ⟨rfl, rfl⟩ := DM.pure_ok h4
    obtain ⟨s2, hl, v2⟩ := DM.mapM_ok
      (fun (i : Nat) (a : Arg) (d : Dag) => ∀ (V : Nat → PBV) (m0 mf : Group.Loc → UInt8),
        d.Cons V m0 mf →
        (a.val V 8).toNat = (z.val V (max aw (8 * n))).toNat >>> (8 * i) % 2 ^ 8)
      (fun i d b d' e => by
        obtain ⟨s, v⟩ := extract_val (DM.dm_ok e)
        exact ⟨s, fun V m0 mf hc => by rw [v V m0 mf hc, BitVec.extractLsb'_toNat]⟩)
      (fun _ _ _ _ hp hs V m0 mf hc => hp V m0 mf (Dag.Cons.mono hs hc)) _ _ _ _ h3
    simp only [List.length_range] at hl
    refine ⟨by simp [hl], s1.trans s2, fun V m0 mf hc i hi => ?_⟩
    have hi' : i < l.length := by simpa using hi
    have := v2 i hi' (by simp; omega) V m0 mf hc
    simp only [List.getElem_range] at this
    simp only [List.getElem_toArray]
    rw [this, v1 V m0 mf (hc.mono s2)]
  split at h
  · rename_i hlt
    obtain ⟨z, d1, h1, h2⟩ := DM.bind_ok h
    obtain ⟨s, v⟩ := zext_val (DM.dm_ok h1)
    refine key z d1 s (fun V m0 mf hc => ?_) h2
    rw [show max aw (8 * n) = 8 * n by omega, v V m0 mf hc,
      BitVec.toNat_setWidth_of_le (by omega)]
  · rename_i hge
    obtain ⟨z, d1, h1, h2⟩ := DM.bind_ok h
    obtain ⟨rfl, rfl⟩ := DM.pure_ok h1
    refine key _ _ (Dag.Sub.refl _) (fun V m0 mf _ => ?_) h2
    rw [show max aw (8 * n) = aw by omega]

/-- The `ite` chain of a gather: `hitOf j` is a condition, `word j` the element `j`; the chain
gives the element of the first index whose condition holds. -/
theorem gather_val {w cnt : Nat} {hitOf word : Nat → DM Arg}
    {m0 : Group.Loc → UInt8} (Hit : (Nat → PBV) → Nat → Prop)
    (Wv : (Nat → PBV) → Nat → BitVec w) (Q : Nat → Prop)
    (hh : ∀ j d a d', (hitOf j).run d = .ok (a, d') → d.Sub d' ∧
      ∀ V mf, d'.Cons V m0 mf → (holds V a ↔ Hit V j))
    (hw : ∀ j d a d', j < cnt → (word j).run d = .ok (a, d') → d.Sub d' ∧ Q j ∧
      ∀ V mf, d'.Cons V m0 mf → a.val V w = Wv V j)
    {d d' : Dag} {r : Arg}
    (h : ((List.range cnt).foldlM (fun acc jj => do
          let j := cnt - 1 - jj
          dm (·.ite w (← hitOf j) (← word j) acc)) (Arg.imm 0)).run d = .ok (r, d')) :
    d.Sub d' ∧ (∀ j < cnt, Q j) ∧ ∀ V mf, d'.Cons V m0 mf → ∀ j0 < cnt, Hit V j0 →
      (∀ j < j0, ¬ Hit V j) → r.val V w = Wv V j0 := by
  have := DM.foldlM_ok (List.range cnt) (fun xs acc d => (∀ j < cnt, cnt - xs.length ≤ j → Q j) ∧
      ∀ V mf, d.Cons V m0 mf → ∀ j0 < cnt,
      cnt - xs.length ≤ j0 → Hit V j0 → (∀ j < j0, cnt - xs.length ≤ j → ¬ Hit V j) →
      acc.val V w = Wv V j0) ?_ (List.range cnt) [] (Arg.imm 0) d r d' rfl ?_ h
  · obtain ⟨s, hq, v⟩ := this
    refine ⟨s, fun j hj => hq j hj (by simp), fun V mf hc j0 hj0 hh0 hlt =>
      v V mf hc j0 hj0 (by simp) hh0 fun j hj _ => hlt j hj⟩
  · intro xs jj rest acc d acc' d' hxs hp e
    have hjj := range_elem hxs
    have hlen : xs.length < cnt := by
      have := congrArg List.length hxs; simp at this; omega
    obtain ⟨a, d1, e1, e2⟩ := DM.bind_ok e
    obtain ⟨b, d2, e3, e4⟩ := DM.bind_ok e2
    obtain ⟨s1, v1⟩ := hh _ _ _ _ e1
    obtain ⟨s2, q2, v2⟩ := hw _ _ _ _ (by omega) e3
    obtain ⟨s3, v3⟩ := ite_val (DM.dm_ok e4)
    refine ⟨s1.trans (s2.trans s3), fun j hj hle => ?_, fun V mf hc j0 hj0 hle hh0 hlt => ?_⟩
    · simp only [List.length_append, List.length_cons, List.length_nil] at hle
      subst hjj
      by_cases hj' : j = cnt - 1 - xs.length
      · rw [hj']; exact q2
      · exact hp.1 j hj (by omega)
    have hc2 := hc.mono s3
    have hc1 := hc2.mono s2
    rw [v3 V m0 mf hc]
    simp only [List.length_append, List.length_cons, List.length_nil] at hle hlt
    have hv1 := (v1 V mf hc1)
    rw [v2 V mf hc2]
    subst hjj
    by_cases hj : j0 = cnt - 1 - xs.length
    · subst hj
      have : holds V a := hv1.mpr hh0
      simp only [holds] at this
      simp [this]
    · have hn : ¬ holds V a := fun ha => hlt _ (by omega) (by omega) (hv1.mp ha)
      simp only [holds, Bool.not_eq_true] at hn
      simp only [hn, Bool.cond_false]
      exact hp.2 V mf ((hc1.mono s1)) j0 hj0 (by omega) hh0 fun j hj hle' => hlt j hj (by omega)
  · exact ⟨fun j hj hle => by simp at hle; omega, fun V mf _ j0 hj0 hle => by simp at hle; omega⟩

/-- Byte-wise gather (`gatherBytes`): for every byte `i < n`, produces the `i`-th byte of the
first element `j0 < cnt` whose condition `Hit V j0` holds. -/
theorem gatherBytes_ok {α : Type} {n cnt : Nat} {getByte : Nat → DM Arg} {hitOf : Nat → DM Arg}
    {m0 : Group.Loc → UInt8} (Hit : (Nat → PBV) → Nat → Prop)
    (Env : α → (Nat → PBV) → Prop) (B : α → (Nat → PBV) → Nat → Nat)
    (hh : ∀ j d a d', (hitOf j).run d = .ok (a, d') → d.Sub d' ∧
      ∀ V mf, d'.Cons V m0 mf → (holds V a ↔ Hit V j))
    (hget : ∀ off d a d', (getByte off).run d = .ok (a, d') → d.Sub d' ∧
      ∀ V mf, d'.Cons V m0 mf → ∀ x, Env x V → (a.val V 8).toNat = B x V off)
    {d d' : Dag} {bs : Array Arg}
    (h : (gatherBytes getByte n cnt hitOf).run d = .ok (bs, d')) :
    bs.size = n ∧ d.Sub d' ∧ ∀ V mf, d'.Cons V m0 mf → ∀ x, Env x V →
      ∀ j0 < cnt, Hit V j0 → (∀ j < j0, ¬ Hit V j) →
      ∀ i < n, (bs[i]!.val V 8).toNat = B x V (j0 * n + i) := by
  unfold gatherBytes at h
  obtain ⟨hits, d1, hhits, h1⟩ := DM.bind_ok h
  obtain ⟨bsL, d2, hbsL, h2⟩ := DM.bind_ok h1
  obtain ⟨rfl, rfl⟩ := DM.pure_ok h2
  obtain ⟨s1, hlen1, vhits⟩ := DM.mapM_ok
    (fun j a dd => ∀ V mf, dd.Cons V m0 mf → (holds V a ↔ Hit V j))
    (fun j d a d' e => hh j d a d' e)
    (fun _ _ _ _ hp hs V mf hc => hp V mf (hc.mono hs))
    (List.range cnt) d hits d1 hhits
  have hhitsA : ∀ j (hj : j < cnt), ∀ V mf, d1.Cons V m0 mf →
      (holds V hits.toArray[j]! ↔ Hit V j) := by
    intro j hj V mf hc
    have h1' : j < hits.length := by rw [hlen1, List.length_range]; exact hj
    rw [getElem!_pos hits.toArray j (by simpa using h1'), List.getElem_toArray]
    have := vhits j h1' (by simpa using hj) V mf hc
    simpa using this
  have hmap : ∀ (is : List Nat) (dd : Dag) (bsL : List Arg) (dd' : Dag),
      d1.Sub dd →
      (is.mapM fun i =>
        (List.range cnt).foldlM (fun acc jj => do
          let j := cnt - 1 - jj
          dm (·.ite 8 hits.toArray[j]! (← getByte (j * n + i)) acc)) (Arg.imm 0)).run dd = .ok (bsL, dd') →
      dd.Sub dd' ∧ bsL.length = is.length ∧
      ∀ k (h1 : k < bsL.length) (h2 : k < is.length),
        ∀ V mf, dd'.Cons V m0 mf → ∀ x, Env x V →
          ∀ j0 < cnt, Hit V j0 → (∀ j < j0, ¬ Hit V j) → (bsL[k].val V 8).toNat = B x V (j0 * n + is[k]) := by
    intro is
    induction is with
    | nil =>
      intro dd bsL dd' _ hnil
      simp only [List.mapM_nil] at hnil
      obtain ⟨rfl, rfl⟩ := DM.pure_ok hnil
      exact ⟨Dag.Sub.refl _, rfl, fun _ h1 => absurd h1 (Nat.not_lt_zero _)⟩
    | cons i is ih =>
      intro dd bsL dd' hsub1 hcons
      simp only [List.mapM_cons] at hcons
      obtain ⟨b, db, hb, hrest⟩ := DM.bind_ok hcons
      obtain ⟨bs1, dd2, hbs1, hpure⟩ := DM.bind_ok hrest
      obtain ⟨rfl, rfl⟩ := DM.pure_ok hpure
      have hfold := DM.foldlM_ok (List.range cnt)
        (fun xs acc da => d1.Sub da ∧ ∀ V mf, da.Cons V m0 mf → ∀ x, Env x V →
          ∀ j0 < cnt, cnt - xs.length ≤ j0 → Hit V j0 →
          (∀ j < j0, cnt - xs.length ≤ j → ¬ Hit V j) → (acc.val V 8).toNat = B x V (j0 * n + i))
        (fun xs jj rest acc da acc' da' hxs hp est => by
          have hjj := range_elem hxs
          have hlen : xs.length < cnt := by have := congrArg List.length hxs; simp at this; omega
          obtain ⟨gb, db', e1, e2⟩ := DM.bind_ok est
          obtain ⟨sb, vb⟩ := hget _ _ _ _ e1
          obtain ⟨si, vi⟩ := ite_val (DM.dm_ok e2)
          refine ⟨sb.trans si, hp.1.trans (sb.trans si), fun V mf hc x hx j0 hj0 hle hh0 hlt => ?_⟩
          have hc1 := hc.mono si
          have hhc := hhitsA (cnt - 1 - jj) (by omega) V mf (hc.mono (hp.1.trans (sb.trans si)))
          rw [vi V m0 mf hc]
          simp only [List.length_append, List.length_cons, List.length_nil] at hle hlt
          subst hjj
          by_cases hj : j0 = cnt - 1 - xs.length
          · subst hj
            have ht : holds V hits.toArray[cnt - 1 - xs.length]! := hhc.mpr hh0
            simp only [holds] at ht
            rw [ht, Bool.cond_true]
            exact vb V mf hc1 x hx
          · have hf : ¬ holds V hits.toArray[cnt - 1 - xs.length]! :=
              fun ha => hlt _ (by omega) (by omega) (hhc.mp ha)
            simp only [holds, Bool.not_eq_true] at hf
            rw [hf, Bool.cond_false]
            exact hp.2 V mf (hc1.mono sb) x hx j0 hj0 (by omega) hh0 fun j hj hle' => hlt j hj (by omega))
        (List.range cnt) [] (Arg.imm 0) dd b db rfl
        ⟨hsub1, fun _ _ _ _ _ _ _ hle => by simp at hle; omega⟩
        hb
      obtain ⟨srest, hlenr, vrest⟩ := ih db bs1 dd' hfold.2.1 hbs1
      refine ⟨hfold.1.trans srest, by simp [hlenr], fun k h1 h2 V mf hc x hx j0 hj0 hh0 hlt => ?_⟩
      cases k with
      | zero => exact hfold.2.2 V mf (hc.mono srest) x hx j0 hj0 (by simp) hh0 fun j hj _ => hlt j hj
      | succ k => exact vrest k (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2) V mf hc x hx j0 hj0 hh0 hlt
  obtain ⟨s2, hlen2, vbs⟩ := hmap (List.range n) d1 bsL d' (Dag.Sub.refl _) hbsL
  refine ⟨by simp [hlen2], s1.trans s2, fun V mf hc x hx j0 hj0 hh0 hlt i hi => ?_⟩
  have hi' : i < bsL.length := by rw [hlen2, List.length_range]; exact hi
  rw [getElem!_pos bsL.toArray i (by simpa using hi'), List.getElem_toArray]
  have := vbs i hi' (by simpa using hi) V mf hc x hx j0 hj0 hh0 hlt
  simpa using this

/-- `chain` gives the value of the first path whose condition holds (the last one's condition
is not read). -/
theorem chain_val {w : Nat} {cs vs : Array Arg} (hn : 0 < vs.size) {d d' : Dag} {r : Arg}
    (h : (chain w cs vs).run d = .ok (r, d')) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf → ∀ i0 < vs.size,
      (i0 + 1 < vs.size → holds V cs[i0]!) → (∀ i < i0, ¬ holds V cs[i]!) →
      r.val V w = vs[i0]!.val V w := by
  unfold chain at h
  have := DM.foldlM_ok (List.range (vs.size - 1)) (fun xs acc d => ∀ V m0 mf, d.Cons V m0 mf →
      ∀ i0 < vs.size, vs.size - 1 - xs.length ≤ i0 → (i0 + 1 < vs.size → holds V cs[i0]!) →
      (∀ i < i0, vs.size - 1 - xs.length ≤ i → ¬ holds V cs[i]!) →
      acc.val V w = vs[i0]!.val V w) ?_ (List.range (vs.size - 1)) [] _ d r d' rfl ?_ h
  · obtain ⟨s, v⟩ := this
    refine ⟨s, fun V m0 mf hc i0 hi0 hh hlt => v V m0 mf hc i0 hi0
      (by simp only [List.nil_append, List.length_range]; omega) hh
      fun i hi _ => hlt i hi⟩
  · intro xs jj rest acc d acc' d' hxs hp e
    have hjj := range_elem hxs
    have hlen : xs.length < vs.size - 1 := by
      have := congrArg List.length hxs; simp at this; omega
    obtain ⟨s, v⟩ := ite_val (DM.dm_ok e)
    refine ⟨s, fun V m0 mf hc i0 hi0 hle hh hlt => ?_⟩
    simp only [List.length_append, List.length_cons, List.length_nil] at hle hlt
    rw [v V m0 mf hc]
    subst hjj
    by_cases hj : i0 = vs.size - 2 - xs.length
    · subst hj
      have := hh (by omega)
      simp only [holds] at this
      simp [this]
    · have hn := hlt (vs.size - 2 - xs.length) (by omega) (by omega)
      simp only [holds, Bool.not_eq_true] at hn
      simp only [hn, Bool.cond_false]
      exact hp V m0 mf (hc.mono s) i0 hi0 (by omega) hh fun i hi hle' => hlt i hi (by omega)
  · intro V m0 mf _ i0 hi0 hle _ _
    simp at hle
    rw [show i0 = vs.size - 1 by omega]

theorem runSM_ok {α : Type} {m : SM α} {obls obls' : Array (Arg × String)} {a : α} {d d' : Dag}
    (h : (runSM m obls).run d = .ok ((a, obls'), d')) :
    m.run { dag := d, obls } = .ok (a, { dag := d', obls := obls' }) := by
  unfold runSM at h
  obtain ⟨d0, d1, h1, h2⟩ := DM.bind_ok h
  simp only [StateT.run, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure,
    Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  split at h2
  · rename_i a' s' hm
    obtain ⟨u, d2, h3, h4⟩ := DM.bind_ok h2
    simp only [StateT.run, set, MonadStateOf.set, StateT.set, pure, Except.pure,
      Except.ok.injEq, Prod.mk.injEq] at h3
    obtain ⟨-, rfl⟩ := h3
    obtain ⟨e1, rfl⟩ := DM.pure_ok h4
    simp only [Prod.mk.injEq] at e1
    obtain ⟨rfl, rfl⟩ := e1
    exact hm
  · exact (DM.throw_ok h2).elim

mutual
theorem SV.eq_of_beq : ∀ {a b : SV}, (a == b) = true → a = b
  | .int w1 a1, .int w2 a2, h => by
    change SV.beq (.int w1 a1) (.int w2 a2) = true at h
    simp only [SV.beq, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, h.2]
  | .flt k1 a1, .flt k2 a2, h => by
    change SV.beq (.flt k1 a1) (.flt k2 a2) = true at h
    simp only [SV.beq, Bool.and_eq_true] at h
    have hk : k1 = k2 := by
      cases k1 <;> cases k2 <;> first | rfl | exact absurd h.1 (by decide)
    have ha : a1 = a2 := by
      have h2 := h.2
      simp only [beq_iff_eq] at h2
      exact h2
    rw [hk, ha]
  | .ptr s1 l1 o1, .ptr s2 l2 o2, h => by
    change SV.beq (.ptr s1 l1 o1) (.ptr s2 l2 o2) = true at h
    simp only [SV.beq, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1, h.1.2, h.2]
  | .vec xs, .vec ys, h => by
    simp only [BEq.beq, SV.beq] at h
    exact congrArg SV.vec (SV.beqList_eq h)
  | .agg xs, .agg ys, h => by
    simp only [BEq.beq, SV.beq] at h
    exact congrArg SV.agg (SV.beqList_eq h)
  | .unset, .unset, _ => rfl
  | .int _ _, .flt _ _, h | .int _ _, .ptr _ _ _, h | .int _ _, .vec _, h | .int _ _, .agg _, h | .int _ _, .unset, h
  | .flt _ _, .int _ _, h | .flt _ _, .ptr _ _ _, h | .flt _ _, .vec _, h | .flt _ _, .agg _, h | .flt _ _, .unset, h
  | .ptr _ _ _, .int _ _, h | .ptr _ _ _, .flt _ _, h | .ptr _ _ _, .vec _, h | .ptr _ _ _, .agg _, h | .ptr _ _ _, .unset, h
  | .vec _, .int _ _, h | .vec _, .flt _ _, h | .vec _, .ptr _ _ _, h | .vec _, .agg _, h | .vec _, .unset, h
  | .agg _, .int _ _, h | .agg _, .flt _ _, h | .agg _, .ptr _ _ _, h | .agg _, .vec _, h | .agg _, .unset, h
  | .unset, .int _ _, h | .unset, .flt _ _, h | .unset, .ptr _ _ _, h | .unset, .vec _, h | .unset, .agg _, h => by
    simp [BEq.beq, SV.beq] at h

theorem SV.beqList_eq : ∀ {xs ys : List SV}, SV.beq.beqList xs ys = true → xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [SV.beq.beqList, Bool.and_eq_true] at h
    rw [SV.eq_of_beq h.1, SV.beqList_eq h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [SV.beq.beqList] at h
end

theorem PEnd.sameStop_spec {a b : PEnd} (h : a.sameStop b = true) :
    (∃ p l pc, a = .barrier p l pc ∧ b = .barrier p l pc) ∨
    (∃ s p c a1 a2 d pc, a = .coll s p c a1 d pc ∧ b = .coll s p c a2 d pc ∧ a1.size = a2.size) ∨
    (a = .done ∧ b = .done) := by
  cases a <;> cases b <;> simp [PEnd.sameStop] at h
  · obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    exact .inl ⟨_, _, _, rfl, rfl⟩
  · obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hsz⟩, rfl⟩, rfl⟩ := h
    exact .inr (.inl ⟨_, _, _, _, _, _, _, rfl, rfl, hsz⟩)
  · exact .inr (.inr ⟨rfl, rfl⟩)

/-! ## Nodes of the DAG -/

/-- The value of an operation node of a DAG that a consistent one extends. -/
theorem node_arg_val {d dZ : Dag} {V : Nat → PBV} {m0 mf : Group.Loc → UInt8} (hs : d.Sub dZ)
    (hV : dZ.Cons V m0 mf) {i : Nat} {m : Node} (hi : d.nodes[i]? = some m) (hop : m.op ≠ .var)
    (w : Nat) : (Arg.node i).val V w = (m.sem i (fun _ => 0) V).setWidth w := by
  have hlt : i < d.nodes.size := by
    rcases Nat.lt_or_ge i d.nodes.size with h | h
    · exact h
    · rw [Array.getElem?_eq_none h] at hi; cases hi
  have hz := (hs.2 i hlt).1
  rw [hi] at hz
  have hlt' : i < dZ.nodes.size := by
    rcases Nat.lt_or_ge i dZ.nodes.size with h | h
    · exact h
    · rw [Array.getElem?_eq_none h] at hz; cases hz
  have hm : dZ.nodes[i] = m := by
    rw [Array.getElem?_eq_getElem hlt'] at hz; exact Option.some.inj hz
  obtain ⟨-, hv, -⟩ := hV i hlt'
  rw [hm] at hv
  simp only [Arg.val]
  rw [hv hop]

/-- A 64-bit extension node of an index: its value is the index's. -/
theorem ext_val {d dZ : Dag} {V : Nat → PBV} {m0 mf : Group.Loc → UInt8} (hs : d.Sub dZ)
    (hV : dZ.Cons V m0 mf) {i : Nat} {e : Node} (he : d.nodes[i]? = some e) (hw : e.w = 64)
    (hop : e.op = .zext ∨ e.op = .sext) (haw : e.aw ≤ 63)
    (hpos : e.op = .sext → 2 * (e.a.val V e.aw).toNat < 2 ^ e.aw) :
    ((Arg.node i).val V 64).toNat = (e.a.val V e.aw).toNat := by
  have hnv : e.op ≠ .var := by rcases hop with h | h <;> rw [h] <;> nofun
  rw [node_arg_val hs hV he hnv]
  obtain ⟨op, w, eaw, a, b, c⟩ := e
  simp only at hw hop haw hpos ⊢
  subst hw
  have := (a.val V eaw).isLt
  have h2 : 2 ^ eaw ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega)
  rcases hop with rfl | rfl
  · simp only [Node.sem, BitVec.toNat_setWidth]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  · simp only [Node.sem, BitVec.toNat_setWidth]
    have hm : (a.val V eaw).msb = false := BitVec.msb_eq_false_iff_two_mul_lt.mpr (hpos rfl)
    rw [BitVec.toNat_signExtend, hm, BitVec.toNat_setWidth]
    simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem extm_val {d dZ : Dag} {V : Nat → PBV} {m0 mf : Group.Loc → UInt8} (hs : d.Sub dZ)
    (hV : dZ.Cons V m0 mf) {a : Arg} {aw : Nat} {sx : Bool} {y : Arg} (haw : aw ≤ 63)
    (hpos : sx = true → 2 * (y.val V aw).toNat < 2 ^ aw)
    (h : (match a with
      | .node i =>
        match d.nodes[i]? with
        | some e =>
          if e.w ≠ 64 then none
          else
            match e.op with
            | .zext => some (e.aw, false, e.a)
            | .sext => some (e.aw, true, e.a)
            | _ => none
        | none => none
      | _ => none : Option (Nat × Bool × Arg)) = some (aw, sx, y)) :
    (a.val V 64).toNat = (y.val V aw).toNat := by
  split at h
  · rename_i i
    split at h
    · rename_i e he
      split at h
      · cases h
      rename_i hw
      have hw' : e.w = 64 := by simpa using hw
      split at h
      · rename_i hz
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ext_val hs hV he hw' (.inl hz) haw (by rw [hz]; nofun)
      · rename_i hz
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ext_val hs hV he hw' (.inr hz) haw fun _ => hpos rfl
      · cases h
    · cases h
  · cases h

/-- The value of an index `scaledOf` finds: `y` extended, times `n` (no wrap). -/
theorem scaledOf_val {d : Dag} {n : Nat} {x : Arg} {aw : Nat} {sx : Bool} {y : Arg}
    (h : scaledOf d n x = some (aw, sx, y)) (haw : aw + Nat.log2 n ≤ 63) (hn : 0 < n)
    {dZ : Dag} {V : Nat → PBV} {m0 mf : Group.Loc → UInt8} (hs : d.Sub dZ)
    (hV : dZ.Cons V m0 mf) (hpos : sx = true → 2 * (y.val V aw).toNat < 2 ^ aw) :
    (x.val V 64).toNat = (y.val V aw).toNat * n := by
  unfold scaledOf at h
  dsimp only at h
  split at h
  · rename_i h1
    have : n = 1 := by simpa using h1
    subst this
    rw [extm_val hs hV (by omega) hpos h, Nat.mul_one]
  · split at h
    · rename_i i
      split at h
      · rename_i m hm
        split at h
        · cases h
        rename_i hw
        have hw' : m.w = 64 := by simpa using hw
        split at h
        · rename_i k hop hb
          split at h
          rotate_left; · cases h
          rename_i hk
          have hk' : k = n := by simpa using hk
          subst hk'
          have hy := extm_val hs hV (by omega) hpos h
          rw [node_arg_val hs hV hm (by rw [hop]; nofun)]
          obtain ⟨op, w, maw, a, b, c⟩ := m
          simp only at hw' hop hb hy ⊢
          subst hw' hop hb
          have hlt := Nat.lt_log2_self (n := k)
          have hyl := (y.val V aw).isLt
          have hb : 2 ^ aw * 2 ^ (k.log2 + 1) ≤ 2 ^ 64 := by
            rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
          have hprod : (y.val V aw).toNat * k < 2 ^ 64 :=
            Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt hyl hlt) hb
          have hk64 : k < 2 ^ 64 :=
            Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega))
          have hkv : ((Arg.imm k).val V 64).toNat = k := by
            simp only [Arg.val, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hk64
          simp only [Node.sem, BitVec.toNat_setWidth, BitVec.toNat_mul, hy, hkv]
          rw [Nat.mod_eq_of_lt hprod, Nat.mod_eq_of_lt hprod]
        · rename_i k hop hb
          split at h
          rotate_left; · cases h
          rename_i hk
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hk
          obtain ⟨_, hk'⟩ := hk
          subst hk'
          have hy := extm_val hs hV (by omega) hpos h
          rw [node_arg_val hs hV hm (by rw [hop]; nofun)]
          obtain ⟨op, w, maw, a, b, c⟩ := m
          simp only at hw' hop hb hy ⊢
          subst hw' hop hb
          have hlk : (2 ^ k).log2 = k := Nat.log2_two_pow
          have hyl := (y.val V aw).isLt
          have hprod : (y.val V aw).toNat * 2 ^ k < 2 ^ 64 := by
            have : 2 ^ aw * 2 ^ k ≤ 2 ^ 64 := by
              rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
            exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hyl (Nat.two_pow_pos k)) this
          have hk64 : k < 2 ^ 64 := Nat.lt_of_lt_of_le (Nat.lt_two_pow_self)
            (Nat.pow_le_pow_right (by omega) (by omega))
          have hkv : ((Arg.imm k).val V 64).toNat = k := by
            simp only [Arg.val, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hk64
          simp only [Node.sem, BitVec.toNat_setWidth, BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft,
            hy, hkv]
          rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt hprod, Nat.mod_eq_of_lt hprod]
        · cases h
      · cases h
    · cases h


/-- `c + b` at 64 bits, with `b` the scaled index `scaledOf` finds and `c = k n`. -/
theorem withK_val {d : Dag} {n : Nat} {b : Arg} {aw : Nat} {sx : Bool} {y : Arg} {c : Nat}
    (hb : scaledOf d n b = some (aw, sx, y)) (hc : c % n = 0) (haw : aw + Nat.log2 n ≤ 63)
    (hn : 0 < n) {dZ : Dag} {V : Nat → PBV} {m0 mf : Group.Loc → UInt8} (hs : d.Sub dZ)
    (hV : dZ.Cons V m0 mf) (hpos : sx = true → 2 * (y.val V aw).toNat < 2 ^ aw)
    (hlt : (c / n + (y.val V aw).toNat) * n < 2 ^ 64) :
    ((Arg.imm c).val V 64 + b.val V 64).toNat = (c / n + (y.val V aw).toNat) * n ∧
      (b.val V 64 + (Arg.imm c).val V 64).toNat = (c / n + (y.val V aw).toNat) * n := by
  have hy := scaledOf_val hb haw hn hs hV hpos
  generalize (y.val V aw).toNat = Y at hy hlt ⊢
  have hcn : c = c / n * n := (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hc)).symm
  have hsum : c + Y * n = (c / n + Y) * n := by rw [Nat.add_mul, ← hcn]
  have hc64 : c < 2 ^ 64 := by rw [Nat.add_mul] at hlt; omega
  have hcv : ((Arg.imm c).val V 64).toNat = c := by
    simp only [Arg.val, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hc64
  rw [BitVec.toNat_add, BitVec.toNat_add, hcv, hy, hsum, Nat.add_comm _ c, hsum,
    Nat.mod_eq_of_lt hlt]
  exact ⟨rfl, rfl⟩

theorem withK_some {d : Dag} {n c : Nat} {b : Arg} {k aw : Nat} {sx : Bool} {y : Arg}
    (h : (if c % n = 0 then (scaledOf d n b).map fun (aw, sx, y) => (c / n, aw, sx, y)
      else none) = some (k, aw, sx, y)) :
    c % n = 0 ∧ k = c / n ∧ scaledOf d n b = some (aw, sx, y) := by
  split at h
  rotate_left; · cases h
  rename_i hc
  cases hsc : scaledOf d n b with
  | none => rw [hsc] at h; cases h
  | some t =>
    obtain ⟨aw', sx', y'⟩ := t
    rw [hsc] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact ⟨hc, rfl, rfl⟩

/-- The value of an offset `indexOf` finds: `k` plus `y` extended, times `n` (no wrap). -/
theorem indexOf_val {d : Dag} {n : Nat} {x : Arg} {k aw : Nat} {sx : Bool} {y : Arg}
    (h : indexOf d n x = some (k, aw, sx, y)) (haw : aw + Nat.log2 n ≤ 63) (hn : 0 < n)
    {dZ : Dag} {V : Nat → PBV} {m0 mf : Group.Loc → UInt8} (hs : d.Sub dZ)
    (hV : dZ.Cons V m0 mf) (hpos : sx = true → 2 * (y.val V aw).toNat < 2 ^ aw)
    (hlt : (k + (y.val V aw).toNat) * n < 2 ^ 64) :
    (x.val V 64).toNat = (k + (y.val V aw).toNat) * n := by
  unfold indexOf at h
  split at h
  · rename_i aw' sx' y' hsc
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    rw [Nat.zero_add]
    exact scaledOf_val hsc haw hn hs hV hpos
  split at h
  rotate_left; · cases h
  rename_i i
  split at h
  rotate_left; · cases h
  rename_i m hm
  split at h
  rotate_left; · cases h
  rename_i hwo
  obtain ⟨hw, hop⟩ := hwo
  rw [node_arg_val hs hV hm (by rw [hop]; nofun)]
  obtain ⟨op, w, maw, a, b, cc⟩ := m
  simp only at hw hop h ⊢
  subst hw hop
  simp only [Node.sem, BitVec.setWidth_eq]
  cases a with
  | imm c =>
    obtain ⟨hc, rfl, hsc⟩ := withK_some h
    exact (withK_val hsc hc haw hn hs hV hpos hlt).1
  | node ia =>
    cases b with
    | imm c =>
      obtain ⟨hc, rfl, hsc⟩ := withK_some h
      exact (withK_val hsc hc haw hn hs hV hpos hlt).2
    | node ib => cases h

section Writes
open AIRLean.Sem.Group (Loc)

/-- Byte `i` of a store at offset `o` of allocation `(as, al)`. -/
def sloc (as al o i : Nat) : Loc := { space := as, alloc := al, off := o + i }

/-- One byte of `explore`'s constant-offset store into the path's writes and write guards. -/
def storeStep (bs : Array Arg) (as al o : Nat) :
    Std.HashMap Loc Arg × Array Loc × Std.HashMap Loc Arg → Nat →
      Std.HashMap Loc Arg × Array Loc × Std.HashMap Loc Arg :=
  fun (w, wo, wc) i =>
    let l : Loc := { space := as, alloc := al, off := o + i }
    (w.insert l bs[i]!, if w.contains l then wo else wo.push l, wc.insert l (.imm 1))

theorem sloc_inj {as al o i j : Nat} (h : sloc as al o i = sloc as al o j) : i = j := by
  simp only [sloc, Loc.mk.injEq] at h; omega

theorem storeFold_spec (bs : Array Arg) (as al o : Nat) (w0 : Std.HashMap Loc Arg)
    (wo0 : Array Loc) (wc0 : Std.HashMap Loc Arg) :
    ∀ k, let F := (List.range k).foldl (storeStep bs as al o) (w0, wo0, wc0)
    (∀ i < k, F.1.get? (sloc as al o i) = some bs[i]!) ∧
    (∀ l, (∀ i < k, l ≠ sloc as al o i) → F.1.get? l = w0.get? l) ∧
    (∀ l ∈ wo0, l ∈ F.2.1) ∧
    (∀ l ∈ F.2.1, l ∈ wo0 ∨ ∃ i < k, l = sloc as al o i) ∧
    ((∀ l, l ∈ wo0 ↔ w0.contains l) → (∀ i < k, sloc as al o i ∈ F.2.1) ∧
      ∀ l, l ∈ F.2.1 ↔ F.1.contains l) ∧
    (∀ i < k, F.2.2.get? (sloc as al o i) = some (.imm 1)) ∧
    (∀ l, (∀ i < k, l ≠ sloc as al o i) → F.2.2.get? l = wc0.get? l)
  | 0 => by simp
  | k + 1 => by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := storeFold_spec bs as al o w0 wo0 wc0 k
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize (List.range k).foldl (storeStep bs as al o) (w0, wo0, wc0) = F at *
    obtain ⟨w, wo, wc⟩ := F
    simp only [storeStep] at *
    have hl : ∀ i, { space := as, alloc := al, off := o + i : Loc } = sloc as al o i := fun _ => rfl
    simp only [hl]
    refine ⟨fun i hi => ?_, fun l hl' => ?_, fun l hl' => ?_, fun l hl' => ?_, fun hw => ?_,
      fun i hi => ?_, fun l hl' => ?_⟩
    · rw [Std.HashMap.get?_insert]
      by_cases hik : i = k
      · subst hik; simp
      · have : (sloc as al o k == sloc as al o i) = false := by
          simp only [beq_eq_false_iff_ne]; exact fun e => hik (sloc_inj e).symm
        rw [this]; exact h1 i (by omega)
    · rw [Std.HashMap.get?_insert]
      have : (sloc as al o k == l) = false := by
        simp only [beq_eq_false_iff_ne]; exact fun e => hl' k (by omega) e.symm
      rw [this]; exact h2 l fun i hi => hl' i (by omega)
    · have := h3 l hl'
      split
      · exact this
      · exact Array.mem_push_of_mem _ this
    · split at hl'
      · rcases h4 l hl' with h | ⟨i, hi, e⟩
        · exact .inl h
        · exact .inr ⟨i, by omega, e⟩
      · rcases Array.mem_push.mp hl' with hl' | rfl
        · rcases h4 l hl' with h | ⟨i, hi, e⟩
          · exact .inl h
          · exact .inr ⟨i, by omega, e⟩
        · exact .inr ⟨k, by omega, rfl⟩
    · obtain ⟨h5a, h5b⟩ := h5 hw
      refine ⟨fun i hi => ?_, fun l => ?_⟩
      · by_cases hik : i = k
        · subst hik
          split
          · rename_i hc; exact (h5b _).mpr hc
          · exact Array.mem_push_self
        · have := h5a i (by omega)
          split
          · exact this
          · exact Array.mem_push_of_mem _ this
      · rw [Std.HashMap.contains_insert]
        split
        · rename_i hc
          rw [h5b l]
          by_cases e : sloc as al o k = l
          · subst e; simp [hc]
          · simp [e]
        · rename_i hc
          rw [Array.mem_push, h5b l]
          by_cases e : sloc as al o k = l
          · subst e; simp
          · have e' : ¬ l = sloc as al o k := fun h => e h.symm
            simp [e, e']
    · rw [Std.HashMap.get?_insert]
      by_cases hik : i = k
      · subst hik; simp
      · have : (sloc as al o k == sloc as al o i) = false := by
          simp only [beq_eq_false_iff_ne]; exact fun e => hik (sloc_inj e).symm
        rw [this]; exact h6 i (by omega)
    · rw [Std.HashMap.get?_insert]
      have : (sloc as al o k == l) = false := by
        simp only [beq_eq_false_iff_ne]; exact fun e => hl' k (by omega) e.symm
      rw [this]; exact h7 l fun i hi => hl' i (by omega)

/-- Inserting the elements of an array into a hash set. -/
theorem hs_foldl_insert {α : Type} [BEq α] [Hashable α] [LawfulBEq α] (xs : Array α)
    (s : Std.HashSet α) : ∀ a, a ∈ xs.foldl (·.insert ·) s ↔ a ∈ xs ∨ a ∈ s := by
  rcases xs with ⟨l⟩
  simp only [List.foldl_toArray', List.mem_toArray]
  induction l generalizing s with
  | nil => simp
  | cons x l ih =>
    intro a
    simp only [List.foldl_cons, ih, Std.HashSet.mem_insert, List.mem_cons, beq_iff_eq]
    constructor
    · rintro (h | h | h)
      · exact .inl (.inr h)
      · exact .inl (.inl h.symm)
      · exact .inr h
    · rintro ((h | h) | h)
      · exact .inr (.inl h.symm)
      · exact .inl h
      · exact .inr (.inr h)

end Writes

/-! ## Concrete bytes -/

section Bytes
open AIRLean.Prove.GroupLink

theorem get!_eq_data (d : ByteArray) (i : Nat) : d.get! i = d.data[i]! := by cases d; rfl

theorem leAt_eq (d : ByteArray) : ∀ n o,
    leAt d o n = leL ((List.range n).map fun i => (d.get! (o + i)).toNat)
  | 0, o => rfl
  | n + 1, o => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, leL, leAt, leAt_eq d n (o + 1)]
    simp only [Nat.add_zero, Function.comp_def, Nat.mul_comm, Nat.add_assoc, Nat.add_comm 1]

theorem leL_byte : ∀ (l : List Nat), (∀ x ∈ l, x < 256) → ∀ i < l.length,
    l[i]! = leL l >>> (8 * i) % 2 ^ 8
  | [], _, i, hi => by simp at hi
  | x :: l, hx, 0, _ => by
    have := hx x (by simp)
    simp only [leL, Nat.mul_zero, Nat.shiftRight_zero]
    show x = _
    omega
  | x :: l, hx, i + 1, hi => by
    have := hx x (by simp)
    have ih := leL_byte l (fun y hy => hx y (by simp [hy])) i (by simpa using hi)
    show l[i]! = _
    rw [ih, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, leL,
      show 8 * (i + 1) = 8 + 8 * i by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul]
    congr 2
    omega

/-- Byte `i` of bytes whose little-endian number is `N`. -/
theorem byte_of_leNat {bs : ByteArray} {i : Nat} (hi : i < bs.size) :
    (bs.data[i]!).toNat = leNat bs >>> (8 * i) % 2 ^ 8 := by
  have := leL_byte ((List.range bs.size).map fun i => (bs.get! (0 + i)).toNat)
    (by simp; intro j _; exact (bs.get! j).toNat_lt) i (by simpa using hi)
  rw [leNat, leAt_eq, ← this]
  simp [hi, get!_eq_data]

/-- The little-endian number of the bytes a load reads. -/
theorem leNat_read (m : Group.Loc → UInt8) (l : Group.Loc) (n : Nat) :
    leNat ⟨((List.range n).map fun i => m (l.add i)).toArray⟩ =
      leL ((List.range n).map fun i => (m (l.add i)).toNat) := by
  rw [leNat, leAt_eq]
  congr 1
  apply List.ext_getElem (by simp [ByteArray.size])
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range, Nat.zero_add, get!_eq_data]
  simp at h2
  simp [h2]

/-- Encoding a float of any bit pattern: the low bytes of the pattern. -/
theorem enc_flt' (L : Layout) (ftz : Bool) {k : FKind} (x : UInt64) :
    ∃ bs, (Concrete.codec L ftz).enc (.float k) (.flt k x) = .ok bs ∧
      bs.size = Concrete.size L (.float k) ∧ leNat bs = x.toNat % 2 ^ (8 * (k.bits / 8)) := by
  have hn8 : k.bits / 8 ≤ 8 := by cases k <;> decide
  refine ⟨_, enc_leaf L ftz _ _ x (k.bits / 8) (size_float L k) ?_, ?_, ?_⟩
  · show L.writeF (255 + 1) _ _ _ _ 0 = _
    simp [Layout.writeF, Layout.resolve, leafBits]; rfl
  · rw [size_putLE, size_float]; simp [zeros, ByteArray.size]
  · rw [leNat_putLE _ _ hn8]

theorem u64_toNat {w : Nat} (hw : w ≤ 64) (b : BitVec w) : (Int.u64 b).toNat = b.toNat := by
  unfold Int.u64
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le b.isLt
    (Nat.pow_le_pow_right (by omega) hw))]

theorem byte_mod {N n i : Nat} (hi : i < n) :
    (N % 2 ^ (8 * n)) >>> (8 * i) % 2 ^ 8 = N >>> (8 * i) % 2 ^ 8 := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    show 8 * n = 8 * i + 8 * (n - i) by omega, Nat.pow_add, Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))]

/-- A store's bytes: the codec's encoding of the concrete value has the bytes `bytesOf` gives. -/
theorem store_enc (L : Layout) (ftz : Bool) {ty : Ty} {v : SV} {x : Arg} {aw n : Nat}
    {bs : Array Arg} {V : Nat → PBV} {xv : Val}
    (hty : (∃ w, ty = .int w ∧ v = .int w x ∧ aw = w ∧ 0 < w ∧ w ≤ 64 ∧ n = (w + 7) / 8) ∨
      (∃ k, ty = .float k ∧ v = .flt k x ∧ aw = k.bits ∧ k ≠ .double ∧ n = k.bits / 8))
    (hbsz : bs.size = n)
    (vbs : ∀ i (hi : i < bs.size), (bs[i].val V 8).toNat = (x.val V aw).toNat >>> (8 * i) % 2 ^ 8)
    (hxv : SVOK V v xv) :
    0 < n ∧ ∃ bsC, (Concrete.codec L ftz).enc ty xv = .ok bsC ∧ bsC.size = n ∧
      bsC.size ≤ (Concrete.codec L ftz).size ty ∧
      ∀ i, i < n → (bsC.data[i]!).toNat = (bs[i]!.val V 8).toNat := by
  rcases hty with ⟨w, rfl, rfl, haw, hw0, hw, rfl⟩ | ⟨k, rfl, rfl, haw, hk, rfl⟩
  · rw [haw] at vbs
    simp only [SVOK] at hxv; subst hxv
    obtain ⟨bsC, he, hs, hl⟩ := enc_int L ftz hw (x := Int.u64 (x.val V w))
      (by rw [u64_toNat hw]; exact BitVec.isLt _)
    refine ⟨by omega, bsC, he, by rw [hs, size_int], by rw [hs]; exact Nat.le_refl _,
      fun i hi => ?_⟩
    rw [byte_of_leNat (by rw [hs, size_int]; exact hi), hl, u64_toNat hw,
      getElem!_pos bs i (by omega), vbs i (by omega)]
  · rw [haw] at vbs
    simp only [SVOK] at hxv; subst hxv
    obtain ⟨bsC, he, hs, hl⟩ := enc_flt' L ftz (k := k) (Int.u64 (x.val V k.bits))
    have hsz : Concrete.size L (.float k) = k.bits / 8 := size_float L k
    have hk64 : k.bits ≤ 64 := by cases k <;> decide
    refine ⟨by cases k <;> simp_all [FKind.bits], bsC, he, by rw [hs, hsz],
      by rw [hs]; exact Nat.le_refl _, fun i hi => ?_⟩
    rw [byte_of_leNat (by rw [hs, hsz]; exact hi), hl, u64_toNat hk64, byte_mod hi,
      getElem!_pos bs i (by omega), vbs i (by omega)]

/-- A load's value: the codec decodes the bytes whose little-endian number is the node `x`
(`8 n` bits) into the value `scalarOf`'s `mk` gives. -/
theorem load_dec (L : Layout) (ftz : Bool) {ty : Ty} {n : Nat} {mk : Arg → DM SV}
    (hsc : scalarOf ty = some (n, mk)) {x : Arg} {d d' : Dag} {sv : SV}
    (h : (mk x).run d = .ok (sv, d')) :
    0 < n ∧ n = (Concrete.codec L ftz).size ty ∧ d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf →
      ∀ bsC : ByteArray, bsC.size = n → leNat bsC = (x.val V (8 * n)).toNat →
      ∃ val, (Concrete.codec L ftz).dec ty bsC = .ok val ∧ SVOK V sv val := by
  unfold scalarOf at hsc
  split at hsc
  · rename_i w
    split at hsc
    rotate_left; · cases hsc
    rename_i hokw
    simp only [okW, Bool.and_eq_true, decide_eq_true_eq] at hokw
    simp only [Option.some.injEq, Prod.mk.injEq] at hsc
    obtain ⟨rfl, rfl⟩ := hsc
    obtain ⟨r, d1, h1, h2⟩ := DM.bind_ok h
    obtain ⟨rfl, rfl⟩ := DM.pure_ok h2
    obtain ⟨s, v⟩ := extract_val (DM.dm_ok h1)
    refine ⟨by omega, (size_int L w).symm, s, fun V m0 mf hc bsC hs hl => ?_⟩
    refine ⟨_, dec_int L ftz hokw.2 (by rw [hs, size_int]), ?_⟩
    simp only [SVOK, Int.u64, v V m0 mf hc, BitVec.extractLsb'_toNat, Nat.shiftRight_zero, hl]
  · rename_i k
    split at hsc
    · cases hsc
    rename_i hkd
    simp only [Option.some.injEq, Prod.mk.injEq] at hsc
    obtain ⟨rfl, rfl⟩ := hsc
    obtain ⟨rfl, rfl⟩ := DM.pure_ok h
    have hk8 : 8 * (k.bits / 8) = k.bits := by cases k <;> rfl
    refine ⟨by cases k <;> simp_all [FKind.bits], (size_float L k).symm, Dag.Sub.refl _,
      fun V m0 mf hc bsC hs hl => ?_⟩
    refine ⟨_, dec_flt L ftz (by rw [hs, size_float]), ?_⟩
    rw [hk8] at hl
    simp only [SVOK, Int.u64, hl]
  · cases hsc

end Bytes

end AIRLean.Prove
