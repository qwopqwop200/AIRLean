import AIRLean.Prove.Codec
import AIRLean.Prove.RunSemVal
import AIRLean.Prove.ProofUtil

/-!
# Soundness of the symbolic composite byte codec (`Codec.lean`)

Proves that `decodeBytes` and `encodeBytes` simulate `Sem.Layout.decode`/`Sem.Layout.encode`
and `Concrete.codec.dec`/`Concrete.codec.enc` for scalars, vectors (except `<N x i1>`), arrays,
and structs, and that `isDense` implies every byte of the encoded region is `stInit`.
-/

namespace AIRLean.Prove
open AIRLean.Symb AIRLean.IR AIRLean.Sem

/-! ## Layout fuel monotonicity & `codecSize` -/

local macro "elim_ne_i1_at " h:ident hne:term : tactic =>
  `(tactic| (split at $h:ident <;> first | exact absurd ‹_› $hne | skip))

private theorem dm_ite_throw_ok {P : Prop} [Decidable P] {e : String} {α : Type} {m rest : DM α}
    {d d' : Dag} {r : α} (h : (if P then m else (throw e >>= fun (_ : PUnit) => rest)).run d = .ok (r, d')) :
    P ∧ m.run d = .ok (r, d') := by
  by_cases hp : P
  · simp only [hp, ↓reduceIte] at h; exact ⟨hp, h⟩
  · simp only [hp, ↓reduceIte] at h; exact (DM.throw_ok (DM.bind_ok h).choose_spec.choose_spec.1).elim

private theorem dm_ite_throw_left_ok {P : Prop} [Decidable P] {e : String} {α : Type} {m rest : DM α}
    {d d' : Dag} {r : α} (h : (if P then (throw e >>= fun (_ : PUnit) => rest) else m).run d = .ok (r, d')) :
    ¬ P ∧ m.run d = .ok (r, d') := by
  by_cases hp : P
  · simp only [hp, ↓reduceIte] at h; exact (DM.throw_ok (DM.bind_ok h).choose_spec.choose_spec.1).elim
  · simp only [hp, ↓reduceIte] at h; exact ⟨hp, h⟩

theorem infoF_mono (L : Layout) : ∀ {f1 f2 : Nat} {ty : Ty} {i : Info},
    f1 ≤ f2 → L.infoF f1 ty = .ok i → L.infoF f2 ty = .ok i
  | 0, _, _, _, _, h => by simp [Layout.infoF] at h
  | f1 + 1, f2 + 1, ty, i, hle, h => by
    have hle' : f1 ≤ f2 := Nat.le_of_succ_le_succ hle
    cases ty with
    | void | int _ | float _ | ptr _ _ | label | metadata | func _ _ =>
      unfold Layout.infoF at h ⊢; exact h
    | vec n e =>
      unfold Layout.infoF at h ⊢; dsimp only at h ⊢
      by_cases h1 : L.resolve e = .int 1
      · simpa [h1] using h
      · elim_ne_i1_at h h1
        obtain ⟨ei, he, hrest⟩ := ProofUtil.except_bind_ok h
        rw [infoF_mono L hle' he]; exact hrest
    | arr n e =>
      unfold Layout.infoF at h ⊢; dsimp only at h ⊢
      obtain ⟨ei, he, hrest⟩ := ProofUtil.except_bind_ok h
      rw [infoF_mono L hle' he]; exact hrest
    | struct fs packed =>
      unfold Layout.infoF at h ⊢; dsimp only at h ⊢
      obtain ⟨is, hfs, hrest⟩ := ProofUtil.except_bind_ok h
      rw [ProofUtil.list_mapM_except_mono (fun _ _ _ ha => infoF_mono L hle' ha) hfs]; exact hrest
    | named nm =>
      unfold Layout.infoF at h ⊢; dsimp only at h ⊢
      cases hlu : L.types.lookup nm with
      | none => simp [hlu] at h
      | some t' => simp only [hlu] at h ⊢; exact infoF_mono L hle' h
  | _ + 1, 0, _, _, hle, _ => by omega

theorem infoF_det (L : Layout) {f1 f2 : Nat} {ty : Ty} {i1 i2 : Info}
    (h1 : L.infoF f1 ty = .ok i1) (h2 : L.infoF f2 ty = .ok i2) : i1 = i2 := by
  by_cases hle : f1 ≤ f2
  · have := infoF_mono L hle h1; rw [this] at h2; exact Except.ok.inj h2
  · have := infoF_mono L (Nat.le_of_not_le hle) h2; rw [this] at h1; exact (Except.ok.inj h1).symm

theorem infoF_resolve_eq (L : Layout) {f : Nat} {ty : Ty} {i : Info}
    (h : L.infoF (f + 1) ty = .ok i) : ∃ f', L.infoF f' (L.resolve ty) = .ok i := by
  cases ty with
  | named nm =>
    unfold Layout.infoF at h; dsimp only at h
    cases hlu : L.types.lookup nm with
    | none => simp [hlu] at h
    | some t' => simp only [hlu] at h; exact ⟨f, by simpa [Layout.resolve, hlu] using h⟩
  | _ => exact ⟨f + 1, by simpa [Layout.resolve] using h⟩

theorem info_size_int (L : Layout) {ty : Ty} {w : Nat} {ti : Info}
    (hres : L.resolve ty = .int w) (hinfo : L.info ty = .ok ti) : ti.size = (w + 7) / 8 := by
  obtain ⟨f', hf'⟩ := infoF_resolve_eq L hinfo; rw [hres] at hf'
  cases f' with | zero => simp [Layout.infoF] at hf' | succ _ => simp [Layout.infoF] at hf'; cases hf'; rfl

theorem info_size_float (L : Layout) {ty : Ty} {k : FKind} {ti : Info}
    (hres : L.resolve ty = .float k) (hinfo : L.info ty = .ok ti) : ti.size = k.bits / 8 := by
  obtain ⟨f', hf'⟩ := infoF_resolve_eq L hinfo; rw [hres] at hf'
  cases f' with | zero => simp [Layout.infoF] at hf' | succ _ => simp [Layout.infoF] at hf'; cases hf'; rfl

theorem info_size_vec (L : Layout) {ty e : Ty} {n : Nat} {ti ei : Info}
    (hres : L.resolve ty = .vec n e) (hne : L.resolve e ≠ .int 1)
    (hinfo : L.info ty = .ok ti) (hei : L.info e = .ok ei) : ti.size = ei.size * n := by
  obtain ⟨f', hf'⟩ := infoF_resolve_eq L hinfo; rw [hres] at hf'
  cases f' with
  | zero => simp [Layout.infoF] at hf'
  | succ _ =>
    unfold Layout.infoF at hf'; dsimp only at hf'; elim_ne_i1_at hf' hne
    obtain ⟨sub, hsub, hret⟩ := ProofUtil.except_bind_ok hf'
    obtain ⟨_, hfe⟩ := infoF_resolve_eq L hei
    cases infoF_det L hsub hfe; cases hret; rfl

theorem info_size_arr (L : Layout) {ty e : Ty} {n : Nat} {ti ei : Info}
    (hres : L.resolve ty = .arr n e) (hinfo : L.info ty = .ok ti) (hei : L.info e = .ok ei) :
    ti.size = ei.alloc * n := by
  obtain ⟨f', hf'⟩ := infoF_resolve_eq L hinfo; rw [hres] at hf'
  cases f' with
  | zero => simp [Layout.infoF] at hf'
  | succ _ =>
    unfold Layout.infoF at hf'
    obtain ⟨sub, hsub, hret⟩ := ProofUtil.except_bind_ok hf'
    cases infoF_det L hsub hei; cases hret; rfl

theorem codecSize_ok (L : Layout) (ftz : Bool) {ty : Ty} {n : Nat}
    (h : codecSize L ty = some n) :
    0 < n ∧ (∃ ti, L.info ty = .ok ti ∧ ti.size = n) ∧ (Concrete.codec L ftz).size ty = n := by
  unfold codecSize at h
  split at h
  · cases hi : L.info ty with
    | error _ => rw [hi] at h; cases h
    | ok ti =>
      rw [hi] at h; dsimp only at h
      split at h
      · simp only [Option.some.injEq] at h; subst h
        exact ⟨by omega, ⟨ti, rfl, rfl⟩, by simp only [Concrete.codec, Concrete.size, hi]; rfl⟩
      · cases h
  · cases h

/-! ## Byte array & little-endian helpers -/

private theorem nat_foldM_of_range {α : Type} {n : Nat} {f : (i : Nat) → i < n → α → R α}
    {g : α → Nat → R α} (hfg : ∀ i (hi : i < n) a, f i hi a = g a i) (a0 : α) :
    n.foldM f a0 = (List.range n).foldlM g a0 := by
  have helper : ∀ (L : (j : Nat) → j ≤ n → α → R α),
      (∀ h a, L 0 h a = .ok a) →
      (∀ j (h : j + 1 ≤ n) a, L (j + 1) h a = f (n - j - 1) (by omega) a >>= L j (by omega)) →
      ∀ j (hj : j ≤ n) (a : α), L j hj a = ((List.range n).drop (n - j)).foldlM g a := by
    intro L hL0 hLs j; induction j with
    | zero => intro hj a; rw [hL0 hj a, Nat.sub_zero, List.drop_of_length_le (by simp)]; rfl
    | succ j ih =>
      intro hj a
      have hdrop : (List.range n).drop (n - (j + 1)) = (n - j - 1) :: (List.range n).drop (n - j) := by
        rw [List.drop_eq_getElem_cons (by simp; omega), List.getElem_range,
          show n - (j + 1) = n - j - 1 by omega, show n - j - 1 + 1 = n - j by omega]
      rw [hLs j hj a, hdrop, List.foldlM_cons, hfg]
      cases g a (n - j - 1) with | error _ => rfl | ok a' => exact ih (by omega) a'
  unfold Nat.foldM
  simpa using helper _ (fun _ _ => rfl) (fun _ _ _ => rfl) n (Nat.le_refl n) a0

private theorem copyArgs_fold_size (dst src : Array Arg) (off : Nat) (l : List Nat) :
    (l.foldl (fun a i => a.set! (off + i) src[i]!) dst).size = dst.size := by
  induction l generalizing dst with
  | nil => rfl
  | cons _ _ ih => rw [List.foldl_cons, ih, Array.size_set!]

theorem copyArgs_size (dst src : Array Arg) (off : Nat) :
    (copyArgs dst src off).size = dst.size := copyArgs_fold_size dst src off (List.range src.size)

theorem copyArgs_getElem! (dst src : Array Arg) (off : Nat) :
    ∀ j, j < dst.size →
      (copyArgs dst src off)[j]! =
        if off ≤ j ∧ j < off + src.size then src[j - off]! else dst[j]! := by
  unfold copyArgs
  have hgen : ∀ (m j : Nat), j < dst.size →
      ((List.range m).foldl (fun a i => a.set! (off + i) src[i]!) dst)[j]! =
        if off ≤ j ∧ j < off + m then src[j - off]! else dst[j]! := by
    intro m; induction m with
    | zero => intro j _; simp; omega
    | succ m ih =>
      intro j hj
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      by_cases heq : j = off + m
      · subst heq
        rw [ProofUtil.array_getElem!_set!_self (by rw [copyArgs_fold_size]; exact hj),
          ite_eq_left (by omega), Nat.add_sub_cancel_left]
      · rw [ProofUtil.array_getElem!_set!_ne _ heq, ih j hj]
        by_cases h1 : off ≤ j ∧ j < off + m <;> simp [h1] <;> omega
  exact hgen src.size

theorem anyEq_ne_of_range (s : ByteArray) (o n : Nat) (c : UInt8)
    (h : ∀ j, o ≤ j → j < o + n → s.get! j ≠ c) : anyEq s o c n = false := by
  induction n generalizing o with
  | zero => rfl
  | succ n ih =>
    simp only [anyEq, show (s.get! o == c) = false by simp [h o (Nat.le_refl _) (by omega)]]
    exact ih (o + 1) (fun j hj1 hj2 => h j (by omega) (by omega))

theorem anyEq_ne_of_all (s : ByteArray) (o n : Nat) (c : UInt8) (hc0 : c ≠ 0)
    (h : ∀ j < s.size, s.get! j ≠ c) : anyEq s o c n = false := by
  apply anyEq_ne_of_range; intro j _ _
  by_cases hlt : j < s.size
  · exact h j hlt
  · rw [get!_eq_data, getElem!_def, Array.getElem?_eq_none (by change s.data.size ≤ j; have : ¬ j < s.data.size := hlt; omega)]
    exact hc0.symm

private theorem leL_lt : ∀ (l : List Nat), (∀ x ∈ l, x < 256) → leL l < 2 ^ (8 * l.length)
  | [], _ => by simp [leL]
  | x :: l, hx => by
    have h1 := hx x (.head _); have h2 := leL_lt l (fun y hy => hx y (.tail _ hy))
    simp only [leL, List.length_cons, Nat.mul_add, Nat.mul_one, Nat.pow_add]
    have h256 : (2 : Nat) ^ 8 = 256 := rfl; omega

private theorem getLE_eq_leL_aux (d : ByteArray) :
    ∀ (n o : Nat), n ≤ 8 →
      (getLE d o n).toNat = leL ((List.range n).map fun i => (d.get! (o + i)).toNat)
  | 0, _, _ => by simp [getLE, leL]
  | n + 1, o, hn => by
    simp only [getLE]
    have hih := getLE_eq_leL_aux d n (o + 1) (by omega)
    have hlt_sub : (getLE d (o + 1) n).toNat < 2 ^ (8 * n) := by
      rw [hih]
      simpa using leL_lt ((List.range n).map fun i => (d.get! (o + 1 + i)).toNat) (by
        intro x hx; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; exact (d.get! _).toNat_lt)
    have hp : 2 ^ (8 * n) ≤ 2 ^ 56 := Nat.pow_le_pow_right (by omega) (by omega)
    have hb0 : (d.get! o).toNat < 256 := (d.get! o).toNat_lt
    have hpow64 : (2 : Nat) ^ 64 = 2 ^ 56 * 256 := by decide
    rw [UInt64.toNat_add, UInt64.toNat_mul, UInt8.toNat_toUInt64, show (256 : UInt64).toNat = 256 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), hih, List.range_succ_eq_map,
      List.map_cons, List.map_map, Nat.add_zero, leL, Nat.mul_comm 256]
    congr 2; congr 1; apply List.ext_getElem (by simp); intro i _ _
    simp only [List.getElem_map, List.getElem_range, Function.comp, Nat.add_assoc, Nat.add_comm 1]

private theorem putLE_get!_in (d : ByteArray) (o : Nat) (x : UInt64) (n j : Nat)
    (hj : j < n) (hlt : o + j < d.size) :
    ((putLE d o x n).get! (o + j)).toNat = (x.toNat >>> (8 * j)) % 256 := by
  induction n generalizing d o x j with
  | zero => omega
  | succ n ih =>
    simp only [putLE]
    cases j with
    | zero =>
      rw [Nat.add_zero, get!_putLE_out _ _ _ _ _ (by omega), get!_set!, ite_eq_left (by omega)]
      simp [UInt64.toNat_toUInt8]
    | succ j =>
      rw [show o + (j + 1) = (o + 1) + j by omega,
        ih (d.set! o x.toUInt8) (o + 1) (x / 256) j (by omega) (by rw [size_set!]; omega),
        UInt64.toNat_div, show (256 : UInt64).toNat = 256 from rfl,
        Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
      congr 2; rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm]

/-! ## Shared codec simulation predicates -/

private abbrev BytesMatch (V : Nat → PBV) (bs : Array Arg) (base : Nat) (dB : ByteArray) : Prop :=
  ∀ i < bs.size, (dB.get! (base + i)).toNat = (bs[i]!.val V 8).toNat

private abbrev BytesClean (n base : Nat) (sB : ByteArray) : Prop :=
  ∀ i < n, sB.get! (base + i) ≠ stPoison ∧ sB.get! (base + i) ≠ stUndef

private abbrev BytesNoPoison (n : Nat) (sB : ByteArray) : Prop :=
  ∀ i < n, sB.get! i ≠ stPoison

private abbrev DenseSpan (n off len : Nat) (sB sB' : ByteArray) : Prop :=
  (∀ j < n, off ≤ j → j < off + len → sB'.get! j = stInit) ∧
  (∀ j < n, (j < off ∨ off + len ≤ j) → sB'.get! j = sB.get! j)

private abbrev DecPost (L : Layout) (fuel : Nat) (ty : Ty) (bs : Array Arg) (off : Nat)
    (sv : SV) (d' : Dag) : Prop :=
  ∀ (V : Nat → PBV) (m0 mf : Group.Loc → UInt8), d'.Cons V m0 mf →
    ∀ (base : Nat) (dB sB : ByteArray),
      BytesMatch V bs base dB → BytesClean bs.size base sB →
      ∃ v, L.readF fuel ty dB sB (base + off) = .ok v ∧ SVOK V sv v

private abbrev EncPost (L : Layout) (fuel : Nat) (ty : Ty) (sv : SV) (dst dst' : Array Arg)
    (off : Nat) (d' : Dag) : Prop :=
  ∀ (V : Nat → PBV) (m0 mf : Group.Loc → UInt8), d'.Cons V m0 mf →
    ∀ (v : Val), SVOK V sv v →
    ∀ (dB sB : ByteArray), dB.size = dst.size → sB.size = dst.size →
      (∀ i < dst.size, (dB.get! i).toNat = (dst[i]!.val V 8).toNat) →
      BytesNoPoison dst.size sB →
      ∃ dB' sB', L.writeF fuel ty v dB sB off = .ok (dB', sB') ∧
        dB'.size = dst.size ∧ sB'.size = dst.size ∧
        (∀ i < dst.size, (dB'.get! i).toNat = (dst'[i]!.val V 8).toNat) ∧
        BytesNoPoison dst.size sB' ∧
        (∀ (ti : Info), isDenseF L fuel ty = true → L.info ty = .ok ti →
          DenseSpan dst.size off ti.size sB sB')

/-! ## `decodeBytesF` / `decodeBytes` soundness -/

private theorem decodeLeafBytes_ok {bs : Array Arg} {off n : Nat} (hn_pos : 0 < n) (hn8 : n ≤ 8)
    {d d1 : Dag} {raw : Arg} (hfit : off + n ≤ bs.size)
    (h1 : (concatBytes ((Array.range n).map fun i => bs.getD (off + i) (.imm 0))).run d = .ok (raw, d1)) :
    d.Sub d1 ∧ ∀ (V : Nat → PBV) (m0 mf : Group.Loc → UInt8), d1.Cons V m0 mf →
      ∀ (base : Nat) (dB sB : ByteArray),
        BytesMatch V bs base dB → BytesClean bs.size base sB →
        (getLE dB (base + off) n).toNat = (raw.val V (8 * n)).toNat ∧
        anyEq sB (base + off) stPoison n = false ∧
        anyEq sB (base + off) stUndef n = false := by
  obtain ⟨s1, v1⟩ := concatBytes_val (by rw [Array.size_map, Array.size_range]; exact hn_pos) h1
  refine ⟨s1, fun V m0 mf hc base dB sB hbytes hst => ⟨?_, ?_, ?_⟩⟩
  · have e1 := v1 V m0 mf hc
    rw [Array.size_map, Array.size_range] at e1
    rw [getLE_eq_leL_aux dB n (base + off) hn8, e1, vals8]
    congr 1; rw [Array.toList_map, Array.toList_range, List.map_map]
    apply List.ext_getElem (by simp); intro i _ h2'
    simp only [List.getElem_map, List.getElem_range, Function.comp]
    have hi : i < n := by simp at h2'; exact h2'
    have hlt : off + i < bs.size := by omega
    rw [Nat.add_assoc, hbytes (off + i) hlt, Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_getElem hlt, Option.getD_some, getElem!_pos bs (off + i) hlt]
  · exact anyEq_ne_of_range sB (base + off) n stPoison fun j hj1 hj2 => by
      have := (hst (j - base) (by omega)).1; rwa [show base + (j - base) = j by omega] at this
  · exact anyEq_ne_of_range sB (base + off) n stUndef fun j hj1 hj2 => by
      have := (hst (j - base) (by omega)).2; rwa [show base + (j - base) = j by omega] at this

/-- Parametric composite decode simulation covering `.vec`, `.arr`, and `.struct`. -/
private theorem decodeItems_ok {α : Type} (L : Layout) (fuel : Nat) (bs : Array Arg) (off : Nat)
    (tyOf : α → Ty) (offOf : α → Nat) (xs : List α) {d d' : Dag} {es : List SV}
    (hitem : ∀ x {d0 d1 : Dag} {sv : SV},
      (decodeBytesF L fuel (tyOf x) bs (off + offOf x)).run d0 = .ok (sv, d1) →
      d0.Sub d1 ∧ DecPost L fuel (tyOf x) bs (off + offOf x) sv d1)
    (h1 : (xs.mapM fun x => decodeBytesF L fuel (tyOf x) bs (off + offOf x)).run d = .ok (es, d')) :
    d.Sub d' ∧ ∀ (V : Nat → PBV) (m0 mf : Group.Loc → UInt8), d'.Cons V m0 mf →
      ∀ (base : Nat) (dB sB : ByteArray),
        BytesMatch V bs base dB → BytesClean bs.size base sB →
        ∃ vs : List Val,
          (xs.mapM fun x => L.readF fuel (tyOf x) dB sB (base + off + offOf x)) = .ok vs ∧
          SVsOK V es vs := by
  obtain ⟨s1, hlen, hall⟩ := DM.mapM_ok
    (fun x ev dd => DecPost L fuel (tyOf x) bs (off + offOf x) ev dd)
    (fun x _ _ _ hm => hitem x hm)
    (fun _ _ _ _ hp hsub V m0 mf hc => hp V m0 mf (hc.mono hsub))
    xs d es d' h1
  refine ⟨s1, fun V m0 mf hc base dB sB hbytes hst => ?_⟩
  obtain ⟨vs, hml, hvlen, hrest⟩ := ProofUtil.list_mapM_except_ok_of_forall
    (f := fun x => L.readF fuel (tyOf x) dB sB (base + off + offOf x))
    (P := fun k _ v => ∀ (hk : k < es.length), SVOK V es[k] v)
    (fun k hk => by
      obtain ⟨v, hrv, hokv⟩ := hall k (by omega) hk V m0 mf hc base dB sB hbytes hst
      exact ⟨v, by rwa [Nat.add_assoc], fun _ => hokv⟩)
  exact ⟨vs, hml, svsOK_of_getElem (by omega) fun i h1 h2 => hrest i h2 (by omega) h1⟩

/-- Symbolic byte decoding simulates `Layout.readF` at arbitrary offset `off`. -/
theorem decodeBytesF_ok (L : Layout) : ∀ (fuel : Nat) (ty : Ty) (bs : Array Arg) (off : Nat)
    {d d' : Dag} {sv : SV},
    (decodeBytesF L fuel ty bs off).run d = .ok (sv, d') →
    d.Sub d' ∧ DecPost L fuel ty bs off sv d'
  | 0, _, _, _, _, _, _, h => (DM.throw_ok h).elim
  | fuel + 1, ty, bs, off, d, d', sv, h => by
    unfold decodeBytesF at h
    cases hres : L.resolve ty with
    | int w =>
      rw [hres] at h; dsimp only at h
      obtain ⟨hokw, h⟩ := dm_ite_throw_ok h
      simp only [okW, Bool.and_eq_true, decide_eq_true_eq] at hokw
      obtain ⟨hw0, hw64⟩ := hokw
      let n := (w + 7) / 8
      obtain ⟨hfit', h⟩ := dm_ite_throw_ok h
      obtain ⟨raw, d1, h1, h2⟩ := DM.bind_ok h
      obtain ⟨ext, d2, h3, h4⟩ := DM.bind_ok h2
      obtain ⟨rfl, rfl⟩ := DM.pure_ok h4
      obtain ⟨s1, hleaf⟩ := decodeLeafBytes_ok (n := n) (by omega) (by omega) hfit' h1
      obtain ⟨s2, v2⟩ := extract_val (DM.dm_ok h3)
      refine ⟨s1.trans s2, fun V m0 mf hc base dB sB hbytes hst => ?_⟩
      obtain ⟨hle_eq, hpo, hud⟩ := hleaf V m0 mf (hc.mono s2) base dB sB hbytes hst
      refine ⟨.int w (getLE dB (base + off) n &&& mask w), ?_, ?_⟩
      · conv => lhs; unfold Layout.readF
        simp only [hres, leafSize, show (w + 7) / 8 = n from rfl, hpo, hud,
          Bool.false_eq_true, ↓reduceIte, readLeaf, hw64]; rfl
      · show Val.int w (getLE dB (base + off) n &&& mask w) = Val.int w (Int.u64 (ext.val V w))
        congr 1; apply UInt64.toNat_inj.mp
        rw [Sem.toNat_and_mask _ _ hw64, hle_eq, u64_toNat hw64, v2 V m0 mf hc,
          BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
    | float k =>
      rw [hres] at h; dsimp only at h
      obtain ⟨hkd, h⟩ := dm_ite_throw_left_ok h
      let n := k.bits / 8
      have ⟨_, hn8, hk8, hk64⟩ := ProofUtil.fkind_layout_facts k
      have hn_pos : 0 < n := by cases k <;> simp_all [FKind.bits, n]
      obtain ⟨hfit', h⟩ := dm_ite_throw_ok h
      obtain ⟨raw, d1, h1, h2⟩ := DM.bind_ok h
      obtain ⟨rfl, rfl⟩ := DM.pure_ok h2
      obtain ⟨s1, hleaf⟩ := decodeLeafBytes_ok (n := n) hn_pos hn8 hfit' h1
      refine ⟨s1, fun V m0 mf hc base dB sB hbytes hst => ?_⟩
      obtain ⟨hle_eq, hpo, hud⟩ := hleaf V m0 mf hc base dB sB hbytes hst
      refine ⟨.flt k (getLE dB (base + off) n), ?_, ?_⟩
      · conv => lhs; unfold Layout.readF
        simp only [hres, leafSize, show k.bits / 8 = n from rfl, hpo, hud,
          Bool.false_eq_true, ↓reduceIte, readLeaf]; rfl
      · show Val.flt k (getLE dB (base + off) n) = Val.flt k (Int.u64 (raw.val V k.bits))
        congr 1; apply UInt64.toNat_inj.mp; rw [← hk8, hle_eq, hk8, u64_toNat hk64]
    | vec n e =>
      rw [hres] at h; dsimp only at h
      have hne1 : L.resolve e ≠ .int 1 := fun he1 => by rw [he1] at h; exact DM.throw_ok h
      elim_ne_i1_at h hne1
      cases hei : L.info e with
      | error _ => rw [hei] at h; exact (DM.throw_ok h).elim
      | ok ei =>
        rw [hei] at h; dsimp only at h
        obtain ⟨es, d1, h1, h2⟩ := DM.bind_ok h; obtain ⟨rfl, rfl⟩ := DM.pure_ok h2
        obtain ⟨s1, hseq⟩ := decodeItems_ok L fuel bs off (fun _ => e) (· * ei.size) (List.range n)
          (fun i _ _ _ hm => decodeBytesF_ok L fuel e bs (off + i * ei.size) hm) h1
        refine ⟨s1, fun V m0 mf hc base dB sB hbytes hst => ?_⟩
        obtain ⟨vs, hml, hvsok⟩ := hseq V m0 mf hc base dB sB hbytes hst
        refine ⟨.vec vs.toArray, ?_, by show SVsOK V es vs.toArray.toList; rwa [List.toList_toArray]⟩
        conv => lhs; unfold Layout.readF
        simp only [hres, hei, bind, Except.bind, Array.mapM_eq_mapM_toList, Array.toList_range, hml, pure, Except.pure]; rfl
    | arr n e =>
      rw [hres] at h; dsimp only at h
      cases hei : L.info e with
      | error _ => rw [hei] at h; exact (DM.throw_ok h).elim
      | ok ei =>
        rw [hei] at h; dsimp only at h
        obtain ⟨es, d1, h1, h2⟩ := DM.bind_ok h; obtain ⟨rfl, rfl⟩ := DM.pure_ok h2
        obtain ⟨s1, hseq⟩ := decodeItems_ok L fuel bs off (fun _ => e) (· * ei.alloc) (List.range n)
          (fun i _ _ _ hm => decodeBytesF_ok L fuel e bs (off + i * ei.alloc) hm) h1
        refine ⟨s1, fun V m0 mf hc base dB sB hbytes hst => ?_⟩
        obtain ⟨vs, hml, hvsok⟩ := hseq V m0 mf hc base dB sB hbytes hst
        refine ⟨.agg vs.toArray, ?_, by show SVsOK V es vs.toArray.toList; rwa [List.toList_toArray]⟩
        conv => lhs; unfold Layout.readF
        simp only [hres, hei, bind, Except.bind, Array.mapM_eq_mapM_toList, Array.toList_range, hml, pure, Except.pure]; rfl
    | struct fs packed =>
      rw [hres] at h; dsimp only at h
      cases hoffs : L.fieldOffsets fs packed with
      | error _ => rw [hoffs] at h; exact (DM.throw_ok h).elim
      | ok offs =>
        rw [hoffs] at h; dsimp only at h
        obtain ⟨es, d1, h1, h2⟩ := DM.bind_ok h; obtain ⟨rfl, rfl⟩ := DM.pure_ok h2
        obtain ⟨s1, hseq⟩ := decodeItems_ok L fuel bs off Prod.fst Prod.snd (fs.zip offs)
          (fun p _ _ _ hm => decodeBytesF_ok L fuel p.1 bs (off + p.2) hm) h1
        refine ⟨s1, fun V m0 mf hc base dB sB hbytes hst => ?_⟩
        obtain ⟨vs, hml, hvsok⟩ := hseq V m0 mf hc base dB sB hbytes hst
        refine ⟨.agg vs.toArray, ?_, by show SVsOK V es vs.toArray.toList; rwa [List.toList_toArray]⟩
        conv => lhs; unfold Layout.readF
        simp only [hres, hoffs, bind, Except.bind, hml, pure, Except.pure]
    | void | ptr _ _ | label | metadata | named _ | func _ _ =>
      rw [hres] at h; exact (DM.throw_ok h).elim

/-- Symbolic `decodeBytes` simulates `Layout.decode` at any byte offset `base` (private `Mem.load`). -/
theorem decodeBytes_ok_mem_at (L : Layout) {ty : Ty} {bs : Array Arg} {d d' : Dag} {sv : SV}
    (h : (decodeBytes L ty bs).run d = .ok (sv, d')) :
    d.Sub d' ∧ ∀ (V : Nat → PBV) (m0 mf : Group.Loc → UInt8), d'.Cons V m0 mf →
      ∀ (base : Nat) (dB sB : ByteArray),
        BytesMatch V bs base dB → BytesClean bs.size base sB →
        ∃ v, L.decode ty dB sB base = .ok v ∧ SVOK V sv v := by
  obtain ⟨hsub, hok⟩ := decodeBytesF_ok L layoutFuel ty bs 0 h
  exact ⟨hsub, fun V m0 mf hc base dB sB hb hs => by simpa [Layout.decode] using hok V m0 mf hc base dB sB hb hs⟩

/-- Symbolic `decodeBytes` simulates `Layout.decode` at offset 0. -/
theorem decodeBytes_ok_mem (L : Layout) {ty : Ty} {bs : Array Arg} {d d' : Dag} {sv : SV}
    (h : (decodeBytes L ty bs).run d = .ok (sv, d')) :
    d.Sub d' ∧ ∀ (V : Nat → PBV) (m0 mf : Group.Loc → UInt8), d'.Cons V m0 mf →
      ∀ (dB sB : ByteArray), dB.size = bs.size →
        (∀ i < bs.size, (dB.get! i).toNat = (bs[i]!.val V 8).toNat) →
        (∀ i < sB.size, sB.get! i ≠ stPoison ∧ sB.get! i ≠ stUndef) →
        ∃ v, L.decode ty dB sB 0 = .ok v ∧ SVOK V sv v := by
  obtain ⟨hsub, hok⟩ := decodeBytes_ok_mem_at L h
  refine ⟨hsub, fun V m0 mf hc dB sB _ hb hs => hok V m0 mf hc 0 dB sB (fun i hi => by simpa using hb i hi) fun i _ => ?_⟩
  by_cases hlt : i < sB.size
  · simpa using hs i hlt
  · simp only [Nat.zero_add, ByteArray.get!, getElem!_def, ByteArray.size] at hlt ⊢
    rw [Array.getElem?_eq_none (by omega)]; decide

/-- Symbolic `decodeBytes` simulates `(Concrete.codec L ftz).dec` (shared/device `GroupEval`). -/
theorem decodeBytes_ok_codec (L : Layout) (ftz : Bool) {ty : Ty} {bs : Array Arg}
    {d d' : Dag} {sv : SV} (hsz : bs.size = (Concrete.codec L ftz).size ty)
    (h : (decodeBytes L ty bs).run d = .ok (sv, d')) :
    d.Sub d' ∧ ∀ (V : Nat → PBV) (m0 mf : Group.Loc → UInt8), d'.Cons V m0 mf →
      ∀ (dB : ByteArray), dB.size = bs.size →
        (∀ i < bs.size, (dB.get! i).toNat = (bs[i]!.val V 8).toNat) →
        ∃ v, (Concrete.codec L ftz).dec ty dB = .ok v ∧ SVOK V sv v := by
  obtain ⟨hsub, hdec⟩ := decodeBytes_ok_mem L h
  refine ⟨hsub, fun V m0 mf hc dB hdSz hbytes => ?_⟩
  obtain ⟨v, hdv, hsv⟩ := hdec V m0 mf hc dB ⟨Array.replicate dB.size stInit⟩ hdSz hbytes fun i hi => by
    simp only [ByteArray.get!, getElem!_def, ByteArray.size] at hi ⊢
    rw [Array.getElem?_eq_getElem hi, Array.getElem_replicate]; decide
  refine ⟨v, ?_, hsv⟩
  simp only [Concrete.codec, Concrete.size] at hsz ⊢
  have hnotlt : ¬ (Concrete.size L ty < dB.size) := by simp only [Concrete.size] at hsz ⊢; omega
  simp only [Concrete.size] at hnotlt; simp only [hnotlt, ↓reduceIte]; exact hdv

/-! ## `encodeBytesF` / `encodeBytes` soundness -/

private theorem encodeLeafBytes_ok {aw n : Nat} {x : Arg} {dst bs : Array Arg} {off : Nat} {d d1 : Dag}
    (h1 : (bytesOf aw n x).run d = .ok (bs, d1)) :
    (copyArgs dst bs off).size = dst.size ∧ d.Sub d1 ∧
    ∀ (V : Nat → PBV) (m0 mf : Group.Loc → UInt8), d1.Cons V m0 mf →
      ∀ (u : UInt64), u.toNat = (x.val V aw).toNat →
      ∀ (dB sB : ByteArray), dB.size = dst.size → sB.size = dst.size →
        (∀ i < dst.size, (dB.get! i).toNat = (dst[i]!.val V 8).toNat) →
        BytesNoPoison dst.size sB →
        (putLE dB off u n).size = dst.size ∧ (fill sB off stInit n).size = dst.size ∧
        (∀ i < dst.size, ((putLE dB off u n).get! i).toNat = ((copyArgs dst bs off)[i]!.val V 8).toNat) ∧
        BytesNoPoison dst.size (fill sB off stInit n) ∧
        ∀ (sz : Nat), sz = n → DenseSpan dst.size off sz sB (fill sB off stInit n) := by
  obtain ⟨hbsz, hs1, hv1⟩ := bytesOf_val h1
  refine ⟨copyArgs_size dst bs off, hs1, fun V m0 mf hc u hu dB sB hdSz hsSz hbytes hnp =>
    ⟨by rw [size_putLE, hdSz], by rw [size_fill, hsSz], ?_, ?_, ?_⟩⟩
  · intro i hi
    rw [copyArgs_getElem! dst bs off i hi]
    by_cases hin : off ≤ i ∧ i < off + bs.size
    · rw [ite_eq_left hin]
      have hput := putLE_get!_in dB off u n (i - off) (by omega) (by omega)
      rw [show off + (i - off) = i by omega, hu] at hput
      rw [hput, getElem!_pos bs (i - off) (by omega), hv1 V m0 mf hc (i - off) (by omega)]
    · rw [ite_eq_right hin, get!_putLE_out dB off _ n i (by omega), hbytes i hi]
  · intro i hi
    rw [get!_fill]
    split
    · decide
    · exact hnp i hi
  · intro sz hsz; exact ⟨fun j _ h1 h2 => by rw [get!_fill, ite_eq_left (by omega)],
      fun j _ hout => by rw [get!_fill, ite_eq_right (by omega)]⟩

/-- Contiguous dense coverage of `[cur, target)` by a list of `(ty, relOffset)` fields. -/
private def DenseItems (L : Layout) (fuel : Nat) : Nat → Nat → List (Ty × Nat) → Prop
  | cur, target, [] => cur = target
  | cur, target, (f, fo) :: rest =>
    ∃ fi, L.info f = .ok fi ∧ fo = cur ∧ isDenseF L fuel f = true ∧
      DenseItems L fuel (cur + fi.size) target rest

private theorem denseItems_le (L : Layout) (fuel : Nat) :
    ∀ {cur target : Nat} {lst : List (Ty × Nat)}, DenseItems L fuel cur target lst → cur ≤ target
  | _, _, [], h => by simp only [DenseItems] at h; omega
  | _, _, (_, _) :: _, ⟨_, _, _, _, hrest⟩ => by have := denseItems_le L fuel hrest; omega

private theorem denseItems_of_go (L : Layout) (fuel : Nat) (ti : Info) :
    ∀ (lst : List (Ty × Nat)) (cur : Nat),
      isDenseF.go L fuel ti cur lst = true → DenseItems L fuel cur ti.size lst
  | [], cur, hg => by simp only [isDenseF.go, beq_iff_eq] at hg; exact hg
  | (f, fo) :: rest, cur, hg => by
    unfold isDenseF.go at hg
    cases hfi : L.info f with
    | error _ => rw [hfi] at hg; cases hg
    | ok fi =>
      rw [hfi] at hg; dsimp only at hg; simp only [Bool.and_eq_true, beq_iff_eq] at hg
      exact ⟨fi, hfi, hg.1.1, hg.1.2, denseItems_of_go L fuel ti rest (cur + fi.size) hg.2⟩

private theorem denseItems_of_seq (L : Layout) (fuel : Nat) {e : Ty} {ei : Info} {stride : Nat}
    (hei : L.info e = .ok ei) (heq : ei.size = stride) (hde : isDenseF L fuel e = true) :
    ∀ (k cur : Nat),
      DenseItems L fuel cur (cur + k * stride) ((List.range k).map fun i => (e, cur + i * stride))
  | 0, cur => by simp [DenseItems]
  | k + 1, cur => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    refine ⟨ei, hei, by simp, hde, ?_⟩
    have hih := denseItems_of_seq L fuel hei heq hde k (cur + stride)
    rw [show cur + ei.size = cur + stride by omega,
      show cur + (k + 1) * stride = cur + stride + k * stride by rw [Nat.succ_mul]; omega]
    have hmap : ((List.range k).map ((fun i => (e, cur + i * stride)) ∘ Nat.succ)) =
        ((List.range k).map fun i => (e, cur + stride + i * stride)) :=
      List.map_congr_left fun i _ => by simp only [Function.comp, Prod.mk.injEq, true_and, Nat.succ_mul]; omega
    rw [hmap]; exact hih

/-- Parametric composite encode simulation covering `.vec`, `.arr`, and `.struct`. -/
private theorem encodeItems_ok (L : Layout) (fuel off : Nat)
    (he_ok : ∀ f ev acc fo {d0 d1 : Dag} {acc' : Array Arg},
      (encodeBytesF L fuel f ev acc (off + fo)).run d0 = .ok (acc', d1) →
      acc'.size = acc.size ∧ d0.Sub d1 ∧ EncPost L fuel f ev acc acc' (off + fo) d1) :
    ∀ (l : List (Ty × Nat × SV)) (acc : Array Arg) (dd : Dag) (r : Array Arg) (dd' : Dag),
      (l.foldlM (fun acc (f, fo, ev) => encodeBytesF L fuel f ev acc (off + fo)) acc).run dd = .ok (r, dd') →
      r.size = acc.size ∧ dd.Sub dd' ∧
      ∀ (V : Nat → PBV) (m0 mf : Group.Loc → UInt8), dd'.Cons V m0 mf →
      ∀ (vs : List Val), SVsOK V (l.map fun x => x.2.2) vs →
      ∀ (dB sB : ByteArray), dB.size = acc.size → sB.size = acc.size →
        (∀ i < acc.size, (dB.get! i).toNat = (acc[i]!.val V 8).toNat) →
        BytesNoPoison acc.size sB →
        ∃ dB' sB',
          ((l.map fun x => x.1).zip ((l.map fun x => x.2.1).zip vs)).foldlM
            (fun ds (f, fo, e) => L.writeF fuel f e ds.1 ds.2 (off + fo)) (dB, sB) = .ok (dB', sB') ∧
          dB'.size = acc.size ∧ sB'.size = acc.size ∧
          (∀ i < acc.size, (dB'.get! i).toNat = (r[i]!.val V 8).toNat) ∧
          BytesNoPoison acc.size sB' ∧
          ∀ (cur target : Nat),
            DenseItems L fuel cur target (l.map fun x => (x.1, x.2.1)) →
            (∀ j < acc.size, off ≤ j → j < off + cur → sB.get! j = stInit) →
            (∀ j < acc.size, off ≤ j → j < off + target → sB'.get! j = stInit) ∧
            (∀ j < acc.size, (j < off + cur ∨ off + target ≤ j) → sB'.get! j = sB.get! j)
  | [], acc, dd, r, dd', hm => by
    simp only [List.foldlM_nil] at hm; obtain ⟨rfl, rfl⟩ := DM.pure_ok hm
    refine ⟨rfl, Dag.Sub.refl _, fun _ _ _ _ vs hvs dB sB hdSz hsSz hbytes hnp => ?_⟩
    cases vs with
    | nil =>
      refine ⟨dB, sB, rfl, hdSz, hsSz, hbytes, hnp, fun cur target hdi hcur => ?_⟩
      simp only [List.map_nil, DenseItems] at hdi; subst hdi; exact ⟨hcur, fun _ _ _ => rfl⟩
    | cons _ _ => exact hvs.elim
  | (f, fo, ev) :: l, acc, dd, r, dd', hm => by
    simp only [List.foldlM_cons] at hm
    obtain ⟨acc1, d1, h1, h2⟩ := DM.bind_ok hm
    obtain ⟨hsz1, hsub1, hok1⟩ := he_ok f ev acc fo h1
    obtain ⟨hsz2, hsub2, hok2⟩ := encodeItems_ok L fuel off he_ok l acc1 d1 r dd' h2
    refine ⟨hsz2.trans hsz1, hsub1.trans hsub2, fun V m0 mf hc vs hvs dB sB hdSz hsSz hbytes hnp => ?_⟩
    cases vs with
    | nil => exact hvs.elim
    | cons v1 vs =>
      obtain ⟨dB1, sB1, hw1, hd1, hs1, hby1, hnp1, hdn1⟩ :=
        hok1 V m0 mf (hc.mono hsub2) v1 hvs.1 dB sB hdSz hsSz hbytes hnp
      obtain ⟨dB2, sB2, hw2, hd2, hs2, hby2, hnp2, hdn2⟩ :=
        hok2 V m0 mf hc vs hvs.2 dB1 sB1
          (hd1.trans hsz1.symm) (hs1.trans hsz1.symm)
          (fun j hj => hby1 j (by omega)) (fun j hj => hnp1 j (by omega))
      refine ⟨dB2, sB2, ?_, hd2.trans hsz1, hs2.trans hsz1,
        fun j hj => hby2 j (by omega), fun j hj => hnp2 j (by omega), fun cur target hdi hcur => ?_⟩
      · simp only [List.map_cons, List.zip_cons_cons, List.foldlM_cons, hw1, bind, Except.bind]; exact hw2
      · rcases hdi with ⟨fi, hfi, hfo, hdf, hrest⟩
        dsimp only at hfo
        obtain ⟨hin1, hout1⟩ := hdn1 fi hdf hfi; rw [hfo] at hin1 hout1
        have hcur1 : ∀ j < acc1.size, off ≤ j → j < off + (cur + fi.size) → sB1.get! j = stInit := fun j hj h1 h2 => by
          by_cases hlt : j < off + cur
          · rw [hout1 j (by omega) (.inl hlt)]; exact hcur j (by omega) h1 hlt
          · exact hin1 j (by omega) (by omega) (by omega)
        obtain ⟨hin2, hout2⟩ := hdn2 (cur + fi.size) target hrest hcur1
        have hleEnd := denseItems_le L fuel hrest
        refine ⟨fun j hj => hin2 j (by omega), fun j hj hout => ?_⟩
        rcases hout with hlt | hge
        · rw [hout2 j (by omega) (.inl (by omega)), hout1 j hj (.inl hlt)]
        · rw [hout2 j (by omega) (.inr hge), hout1 j hj (.inr (by omega))]

private theorem list_foldlM_map_eq {M : Type → Type} [Monad M] {α β γ : Type}
    (f : β → γ → M β) (g : α → γ) :
    ∀ (l : List α) (init : β), (l.map g).foldlM f init = l.foldlM (fun acc a => f acc (g a)) init
  | [], _ => rfl
  | _ :: l, init => by simp only [List.map_cons, List.foldlM_cons]; congr; funext b; exact list_foldlM_map_eq f g l b

private theorem range_zip3_eq {e : Ty} {stride : Nat} (svOf : Nat → SV) (vs : Array Val) :
    let l := (List.range vs.size).map fun i => (e, i * stride, svOf i)
    ((l.map fun x => x.1).zip ((l.map fun x => x.2.1).zip vs.toList)) =
      (List.range vs.size).map fun i => (e, i * stride, vs[i]!) := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  have hi : i < vs.size := by simp at h2; exact h2
  simp [Array.getElem_toList, getElem!_pos vs i hi]

private theorem encodeSeq_ok (L : Layout) {fuel n stride : Nat} {e : Ty} {ei : Info}
    {es : List SV} {dst dst' : Array Arg} {off : Nat} {d d' : Dag}
    (hesLen : es.length = n) (hei : L.info e = .ok ei)
    (he_ok : ∀ f ev acc fo {d0 d1 : Dag} {acc' : Array Arg},
      (encodeBytesF L fuel f ev acc (off + fo)).run d0 = .ok (acc', d1) →
      acc'.size = acc.size ∧ d0.Sub d1 ∧ EncPost L fuel f ev acc acc' (off + fo) d1)
    (h : ((List.range n).foldlM (fun acc i => encodeBytesF L fuel e es[i]! acc (off + i * stride)) dst).run d = .ok (dst', d')) :
    dst'.size = dst.size ∧ d.Sub d' ∧
    ∀ (V : Nat → PBV) (m0 mf : Group.Loc → UInt8), d'.Cons V m0 mf →
      ∀ (vs : Array Val), SVsOK V es vs.toList →
      ∀ (dB sB : ByteArray), dB.size = dst.size → sB.size = dst.size →
        (∀ i < dst.size, (dB.get! i).toNat = (dst[i]!.val V 8).toNat) →
        BytesNoPoison dst.size sB →
        ∃ dB' sB',
          vs.size.foldM (init := (dB, sB)) (fun i _ ds => L.writeF fuel e vs[i] ds.1 ds.2 (off + i * stride)) = .ok (dB', sB') ∧
          dB'.size = dst.size ∧ sB'.size = dst.size ∧
          (∀ i < dst.size, (dB'.get! i).toNat = (dst'[i]!.val V 8).toNat) ∧
          BytesNoPoison dst.size sB' ∧
          (ei.size = stride → isDenseF L fuel e = true → DenseSpan dst.size off (stride * n) sB sB') := by
  let items := (List.range n).map fun i => (e, i * stride, es[i]!)
  have h' : (items.foldlM (fun acc (f, fo, ev) => encodeBytesF L fuel f ev acc (off + fo)) dst).run d = .ok (dst', d') := by
    simpa only [items, list_foldlM_map_eq] using h
  obtain ⟨hsz', hsub, hresF⟩ := encodeItems_ok L fuel off he_ok items dst d dst' d' h'
  have hmap_es : (items.map fun x => x.2.2) = es := by
    apply List.ext_getElem (by simp [items, hesLen])
    intro i h1 h2; simp only [items, List.map_map, List.getElem_map, List.getElem_range, Function.comp]
    rw [getElem!_pos es i h2]
  refine ⟨hsz', hsub, fun V m0 mf hc vs hv dB sB hdSz hsSz hbytes hnp => ?_⟩
  have hvsSz : vs.size = n := by have := SVsOK.length hv; simp at this; omega
  obtain ⟨dB', sB', hfm, hd', hs', hby', hnp', hdn'⟩ :=
    hresF V m0 mf hc vs.toList (by rwa [hmap_es]) dB sB hdSz hsSz hbytes hnp
  refine ⟨dB', sB', ?_, hd', hs', hby', hnp', fun heqS hde => ?_⟩
  · rw [nat_foldM_of_range (g := fun ds i => L.writeF fuel e vs[i]! ds.1 ds.2 (off + i * stride))
      (fun i hi _ => by rw [getElem!_pos vs i (by omega)])]
    have hzip : ((items.map fun x => x.1).zip ((items.map fun x => x.2.1).zip vs.toList)) =
        (List.range vs.size).map fun i => (e, i * stride, vs[i]!) := by
      have hr := range_zip3_eq (e := e) (stride := stride) (fun i => es[i]!) vs
      simpa only [items, hvsSz] using hr
    rw [hzip, list_foldlM_map_eq] at hfm; exact hfm
  · have hdi : DenseItems L fuel 0 (n * stride) (items.map fun x => (x.1, x.2.1)) := by
      simpa only [items, List.map_map, Function.comp_def, Nat.zero_add]
        using denseItems_of_seq L fuel hei heqS hde n 0
    obtain ⟨hin, hout⟩ := hdn' 0 (n * stride) hdi (fun _ _ h1 h2 => by omega)
    rw [Nat.mul_comm stride n]
    exact ⟨hin, fun j hj ho => hout j hj (by simpa using ho)⟩

private theorem zip3_map_snd2 {α β γ : Type} :
    ∀ (l1 : List α) (l2 : List β) (l3 : List γ), l1.length = l3.length → l2.length = l3.length →
      ((l1.zip (l2.zip l3)).map fun x => x.2.2) = l3
  | [], _, [], _, _ => rfl
  | _ :: l1, _ :: l2, _ :: l3, h1, h2 => by simp [zip3_map_snd2 l1 l2 l3 (by simpa using h1) (by simpa using h2)]
  | [], _, _ :: _, h1, _ | _ :: _, [], _ :: _, _, h2 | _ :: _, _, [], h1, _ => by simp at *

private theorem zip3_map_fst12 {α β γ : Type} :
    ∀ (l1 : List α) (l2 : List β) (l3 : List γ), l1.length = l3.length → l2.length = l3.length →
      ((l1.zip (l2.zip l3)).map fun x => (x.1, x.2.1)) = l1.zip l2
  | [], l2, _, _, _ => by cases l2 <;> rfl
  | _ :: l1, _ :: l2, _ :: l3, h1, h2 => by simp [zip3_map_fst12 l1 l2 l3 (by simpa using h1) (by simpa using h2)]
  | _ :: _, [], _ :: _, _, h2 | _ :: _, _, [], h1, _ => by simp at *

/-- Symbolic byte encoding simulates `Layout.writeF`, never introduces `stPoison`, and when
`isDenseF` holds marks every byte of `[off, off + ti.size)` as `stInit`. -/
theorem encodeBytesF_ok (L : Layout) : ∀ (fuel : Nat) (ty : Ty) (sv : SV) (dst : Array Arg) (off : Nat)
    {d d' : Dag} {dst' : Array Arg},
    (encodeBytesF L fuel ty sv dst off).run d = .ok (dst', d') →
    dst'.size = dst.size ∧ d.Sub d' ∧ EncPost L fuel ty sv dst dst' off d'
  | 0, _, _, _, _, _, _, _, h => (DM.throw_ok h).elim
  | fuel + 1, ty, sv, dst, off, d, d', dst', h => by
    unfold encodeBytesF at h
    cases hres : L.resolve ty with
    | int w =>
      rw [hres] at h
      cases sv with
      | int w' x =>
        dsimp only at h
        obtain ⟨hcond, h'⟩ := dm_ite_throw_ok h
        simp only [Bool.and_eq_true, beq_iff_eq, okW, decide_eq_true_eq] at hcond
        obtain ⟨rfl, hw0, hw64⟩ := hcond
        obtain ⟨bs, d1, h1, h2⟩ := DM.bind_ok h'; obtain ⟨rfl, rfl⟩ := DM.pure_ok h2
        obtain ⟨hsz, hs1, hleaf⟩ := encodeLeafBytes_ok h1
        refine ⟨hsz, hs1, fun V m0 mf hc v hv dB sB hdSz hsSz hbytes hnp => ?_⟩
        have hv : v = .int w (Int.u64 (x.val V w)) := hv; subst hv
        have hm : (Int.u64 (x.val V w) &&& mask w).toNat = (x.val V w).toNat := by
          rw [Sem.toNat_and_mask _ _ hw64, u64_toNat hw64, Nat.mod_eq_of_lt (BitVec.isLt _)]
        obtain ⟨hd', hs', hby', hnp', hdn'⟩ := hleaf V m0 mf hc _ hm dB sB hdSz hsSz hbytes hnp
        refine ⟨putLE dB off (Int.u64 (x.val V w) &&& mask w) ((w + 7) / 8), fill sB off stInit ((w + 7) / 8),
          ?_, hd', hs', hby', hnp', fun ti _ hinfo => hdn' ti.size (info_size_int L hres hinfo)⟩
        conv => lhs; unfold Layout.writeF
        simp only [hres, leafBits, hw64]; rfl
      | _ => exact (DM.throw_ok h).elim
    | float k =>
      rw [hres] at h
      cases sv with
      | flt k' x =>
        dsimp only at h
        obtain ⟨hcond, h'⟩ := dm_ite_throw_ok h
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hcond
        cases fkind_beq hcond.1
        obtain ⟨bs, d1, h1, h2⟩ := DM.bind_ok h'; obtain ⟨rfl, rfl⟩ := DM.pure_ok h2
        obtain ⟨hsz, hs1, hleaf⟩ := encodeLeafBytes_ok h1
        refine ⟨hsz, hs1, fun V m0 mf hc v hv dB sB hdSz hsSz hbytes hnp => ?_⟩
        have hv : v = .flt k (Int.u64 (x.val V k.bits)) := hv; subst hv
        obtain ⟨hd', hs', hby', hnp', hdn'⟩ :=
          hleaf V m0 mf hc (Int.u64 (x.val V k.bits)) (u64_toNat (fkind_bits_le k) _) dB sB hdSz hsSz hbytes hnp
        refine ⟨putLE dB off (Int.u64 (x.val V k.bits)) (k.bits / 8), fill sB off stInit (k.bits / 8),
          ?_, hd', hs', hby', hnp', fun ti _ hinfo => hdn' ti.size (info_size_float L hres hinfo)⟩
        conv => lhs; unfold Layout.writeF
        simp only [hres, leafBits]; rfl
      | _ => exact (DM.throw_ok h).elim
    | vec n e =>
      rw [hres] at h
      cases sv with
      | vec es =>
        dsimp only at h
        have hne1 : L.resolve e ≠ .int 1 := fun he1 => by rw [he1] at h; exact DM.throw_ok h
        elim_ne_i1_at h hne1
        obtain ⟨hlen, h⟩ := dm_ite_throw_ok h
        have hesLen : es.length = n := beq_iff_eq.mp hlen
        cases hei : L.info e with
        | error _ => rw [hei] at h; exact (DM.throw_ok h).elim
        | ok ei =>
          rw [hei] at h; dsimp only at h
          obtain ⟨hsz', hsub, hseq⟩ := encodeSeq_ok L hesLen hei
            (fun f ev acc fo _ _ _ hm => encodeBytesF_ok L fuel f ev acc (off + fo) hm) h
          refine ⟨hsz', hsub, fun V m0 mf hc v hv dB sB hdSz hsSz hbytes hnp => ?_⟩
          cases v with
          | vec vs =>
            have hvsSz : vs.size = n := by have := SVsOK.length hv; simp at this; omega
            obtain ⟨dB', sB', hfm, hd', hs', hby', hnp', hdn'⟩ := hseq V m0 mf hc vs hv dB sB hdSz hsSz hbytes hnp
            refine ⟨dB', sB', ?_, hd', hs', hby', hnp', fun ti hdense hinfo => ?_⟩
            · conv => lhs; unfold Layout.writeF
              simp only [hres, hvsSz, ne_eq, not_true_eq_false, ↓reduceIte, hei, bind, Except.bind]; exact hfm
            · unfold isDenseF at hdense; rw [hres] at hdense; dsimp only at hdense; elim_ne_i1_at hdense hne1
              simp only [Bool.and_eq_true] at hdense
              rw [info_size_vec L hres hne1 hinfo hei]; exact hdn' rfl hdense.2
          | _ => exact hv.elim
      | _ => exact (DM.throw_ok h).elim
    | arr n e =>
      rw [hres] at h
      cases sv with
      | agg es =>
        dsimp only at h
        obtain ⟨hlen, h⟩ := dm_ite_throw_ok h
        have hesLen : es.length = n := beq_iff_eq.mp hlen
        cases hei : L.info e with
        | error _ => rw [hei] at h; exact (DM.throw_ok h).elim
        | ok ei =>
          rw [hei] at h; dsimp only at h
          obtain ⟨hsz', hsub, hseq⟩ := encodeSeq_ok L hesLen hei
            (fun f ev acc fo _ _ _ hm => encodeBytesF_ok L fuel f ev acc (off + fo) hm) h
          refine ⟨hsz', hsub, fun V m0 mf hc v hv dB sB hdSz hsSz hbytes hnp => ?_⟩
          cases v with
          | agg vs =>
            have hvsSz : vs.size = n := by have := SVsOK.length hv; simp at this; omega
            obtain ⟨dB', sB', hfm, hd', hs', hby', hnp', hdn'⟩ := hseq V m0 mf hc vs hv dB sB hdSz hsSz hbytes hnp
            refine ⟨dB', sB', ?_, hd', hs', hby', hnp', fun ti hdense hinfo => ?_⟩
            · conv => lhs; unfold Layout.writeF
              simp only [hres, hvsSz, ne_eq, not_true_eq_false, ↓reduceIte, hei, bind, Except.bind]; exact hfm
            · unfold isDenseF at hdense; simp only [hres, hei, Bool.and_eq_true, beq_iff_eq] at hdense
              rw [info_size_arr L hres hinfo hei]; exact hdn' hdense.1.2 hdense.2
          | _ => exact hv.elim
      | _ => exact (DM.throw_ok h).elim
    | struct fs packed =>
      rw [hres] at h
      cases sv with
      | agg es =>
        dsimp only at h
        obtain ⟨hlen, h⟩ := dm_ite_throw_ok h
        have hesLen : es.length = fs.length := beq_iff_eq.mp hlen
        cases hoffs : L.fieldOffsets fs packed with
        | error _ => rw [hoffs] at h; exact (DM.throw_ok h).elim
        | ok offs =>
          rw [hoffs] at h; dsimp only at h
          obtain ⟨hsz', hsub, hresF⟩ := encodeItems_ok L fuel off
            (fun f ev acc fo _ _ _ hm => encodeBytesF_ok L fuel f ev acc (off + fo) hm)
            (fs.zip (offs.zip es)) dst d dst' d' h
          refine ⟨hsz', hsub, fun V m0 mf hc v hv dB sB hdSz hsSz hbytes hnp => ?_⟩
          cases v with
          | agg vs =>
            have hvsSz : vs.size = fs.length := by have := SVsOK.length hv; simp at this; omega
            have hoffs_len : offs.length = fs.length := by
              unfold Layout.fieldOffsets at hoffs
              obtain ⟨is, hm, hret⟩ := ProofUtil.except_bind_ok hoffs; cases hret
              simpa [structLayout, ProofUtil.list_mapM_except_length hm] using (structGo_spec packed is 0 1).2.2.1
            have hmap_es := zip3_map_snd2 fs offs es hesLen.symm (by omega)
            have hmap_fo := zip3_map_fst12 fs offs es hesLen.symm (by omega)
            have hmap_f : ((fs.zip (offs.zip es)).map fun x => x.1) = fs := by
              simpa [List.map_map, Function.comp_def, List.map_fst_zip (by omega : fs.length ≤ offs.length)]
                using congrArg (List.map Prod.fst) hmap_fo
            have hmap_o : ((fs.zip (offs.zip es)).map fun x => x.2.1) = offs := by
              simpa [List.map_map, Function.comp_def, List.map_snd_zip (by omega : offs.length ≤ fs.length)]
                using congrArg (List.map Prod.snd) hmap_fo
            obtain ⟨dB', sB', hfm, hd', hs', hby', hnp', hdn'⟩ :=
              hresF V m0 mf hc vs.toList (by rwa [hmap_es]) dB sB hdSz hsSz hbytes hnp
            rw [hmap_f, hmap_o] at hfm
            refine ⟨dB', sB', ?_, hd', hs', hby', hnp', fun ti hdense hinfo => ?_⟩
            · conv => lhs; unfold Layout.writeF
              simp only [hres, hvsSz, ne_eq, not_true_eq_false, ↓reduceIte, hoffs, bind, Except.bind]; exact hfm
            · unfold isDenseF at hdense; simp only [hres, hinfo, hoffs, Bool.and_eq_true] at hdense
              obtain ⟨hin, hout⟩ := hdn' 0 ti.size
                (hmap_fo.symm ▸ denseItems_of_go L fuel ti (fs.zip offs) 0 hdense.2) (fun _ _ h1 h2 => by omega)
              exact ⟨hin, fun j hj ho => hout j hj (by simpa using ho)⟩
          | _ => exact hv.elim
      | _ => exact (DM.throw_ok h).elim
    | void | ptr _ _ | label | metadata | named _ | func _ _ =>
      rw [hres] at h; exact (DM.throw_ok h).elim

/-- Symbolic `encodeBytes` simulates `Layout.encode`, never produces `stPoison`, and when
`isDense` holds produces an all-`stInit` byte-state array. -/
theorem encodeBytes_ok_mem (L : Layout) {ty : Ty} {sv : SV} {n : Nat} {d d' : Dag}
    {bs : Array Arg} (h : (encodeBytes L ty sv n).run d = .ok (bs, d')) :
    bs.size = n ∧ d.Sub d' ∧
    ∀ (V : Nat → PBV) (m0 mf : Group.Loc → UInt8), d'.Cons V m0 mf →
      ∀ (v : Val), SVOK V sv v →
        ∃ dB sB, L.encode ty v n = .ok (dB, sB) ∧
          dB.size = n ∧ sB.size = n ∧
          (∀ i < n, (dB.get! i).toNat = (bs[i]!.val V 8).toNat) ∧
          (∀ i < n, sB.get! i ≠ stPoison) ∧
          (∀ ti, isDense L ty = true → L.info ty = .ok ti → ti.size = n →
            ∀ j < n, sB.get! j = stInit) := by
  obtain ⟨hsz, hsub, hok⟩ := encodeBytesF_ok L layoutFuel ty sv (Array.replicate n (.imm 0)) 0 h
  simp only [Array.size_replicate] at hsz
  refine ⟨hsz, hsub, fun V m0 mf hc v hv => ?_⟩
  obtain ⟨dB, sB, hw, hdSz, hsSz, hbytes, hnp, hdn⟩ := hok V m0 mf hc v hv
    (zeros n) ⟨Array.replicate n stUndef⟩
    (by simp [zeros, ByteArray.size]) (by simp [ByteArray.size])
    (fun i hi => by
      simp only [Array.size_replicate] at hi
      rw [get!_eq_data, getElem!_pos _ i (by simp [zeros]; exact hi),
        getElem!_pos _ i (by simp; exact hi)]; simp [zeros])
    (fun i hi => by
      simp only [Array.size_replicate] at hi
      rw [get!_eq_data, getElem!_pos _ i (by simp; exact hi)]; simp; decide)
  simp only [Array.size_replicate] at hdSz hsSz hbytes hnp hdn
  exact ⟨dB, sB, hw, hdSz, hsSz, hbytes, hnp, fun ti hdense hinfo htis j hj =>
    (hdn ti hdense hinfo).1 j hj (Nat.zero_le _) (by omega)⟩

/-- Symbolic `encodeBytes` simulates `(Concrete.codec L ftz).enc` (shared/device `GroupEval`). -/
theorem encodeBytes_ok_codec (L : Layout) (ftz : Bool) {ty : Ty} {sv : SV} {n : Nat}
    {d d' : Dag} {bs : Array Arg} (hn : n = (Concrete.codec L ftz).size ty)
    (h : (encodeBytes L ty sv n).run d = .ok (bs, d')) :
    bs.size = n ∧ d.Sub d' ∧
    ∀ (V : Nat → PBV) (m0 mf : Group.Loc → UInt8), d'.Cons V m0 mf →
      ∀ (v : Val), SVOK V sv v →
        ∃ bsC : ByteArray, (Concrete.codec L ftz).enc ty v = .ok bsC ∧
          bsC.size = n ∧ bsC.size ≤ (Concrete.codec L ftz).size ty ∧
          ∀ i < n, (bsC.data[i]!).toNat = (bs[i]!.val V 8).toNat := by
  obtain ⟨hsz, hsub, hok⟩ := encodeBytes_ok_mem L h
  refine ⟨hsz, hsub, fun V m0 mf hc v hv => ?_⟩
  obtain ⟨dB, sB, henc, hdSz, hsSz, hbytes, hnp, -⟩ := hok V m0 mf hc v hv
  have hpo : anyEq sB 0 stPoison n = false :=
    anyEq_ne_of_all sB 0 n stPoison (by decide) fun j hj => hnp j (by omega)
  refine ⟨dB, ?_, hdSz, by omega, fun i hi => by simpa [ByteArray.get!] using hbytes i hi⟩
  simp only [Concrete.codec] at hn ⊢; rw [← hn]
  simp only [henc, bind, Except.bind, hpo, Bool.false_eq_true, ↓reduceIte]; rfl

end AIRLean.Prove
