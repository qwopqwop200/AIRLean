import AIRLean.Prove.Codec
import AIRLean.Prove.RunSemVal

/-!
# Soundness of the symbolic composite byte codec (`Codec.lean`)

Proves that `decodeBytes` and `encodeBytes` simulate `Sem.Layout.decode`/`Sem.Layout.encode`
and `Concrete.codec.dec`/`Concrete.codec.enc` for scalars, vectors (except `<N x i1>`), arrays,
and structs, and that `isDense` implies every byte of the encoded region is `stInit`.
-/

namespace AIRLean.Prove
open AIRLean.Symb AIRLean.IR AIRLean.Sem

set_option linter.unusedSimpArgs false

/-! ## Layout fuel monotonicity & `codecSize` -/

theorem infoF_mono (L : Layout) : ∀ {f1 f2 : Nat} {ty : Ty} {i : Info},
    f1 ≤ f2 → L.infoF f1 ty = .ok i → L.infoF f2 ty = .ok i
  | 0, _, _, _, _, h => by simp [Layout.infoF] at h
  | f1 + 1, f2 + 1, ty, i, hle, h => by
    have hle' : f1 ≤ f2 := Nat.le_of_succ_le_succ hle
    cases ty with
    | void | int _ | float _ | ptr _ _ | label | metadata | func _ _ =>
      simpa [Layout.infoF] using h
    | vec n e =>
      unfold Layout.infoF at h ⊢
      dsimp only at h ⊢
      cases hre : L.resolve e with
      | int w =>
        cases w with
        | succ m =>
          cases m with
          | zero => simpa [hre] using h
          | succ m' =>
            simp only [hre, bind, Except.bind] at h ⊢
            cases he : L.infoF f1 (.int (m' + 2)) with
            | error err => rw [he] at h; cases h
            | ok ei => rw [he] at h; rw [infoF_mono L hle' he]; exact h
        | zero =>
          simp only [hre, bind, Except.bind] at h ⊢
          cases he : L.infoF f1 (.int 0) with
          | error err => rw [he] at h; cases h
          | ok ei => rw [he] at h; rw [infoF_mono L hle' he]; exact h
      | _ =>
        simp only [hre, bind, Except.bind] at h ⊢
        cases he : L.infoF f1 _ with
        | error err => rw [he] at h; cases h
        | ok ei => rw [he] at h; rw [infoF_mono L hle' he]; exact h
    | arr n e =>
      unfold Layout.infoF at h ⊢
      simp only [bind, Except.bind] at h ⊢
      cases he : L.infoF f1 e with
      | error err => rw [he] at h; cases h
      | ok ei => rw [he] at h; rw [infoF_mono L hle' he]; exact h
    | struct fs packed =>
      unfold Layout.infoF at h ⊢
      simp only [bind, Except.bind] at h ⊢
      have hmap : ∀ (l : List Ty) (is : List Info),
          l.mapM (L.infoF f1) = .ok is → l.mapM (L.infoF f2) = .ok is := by
        intro l; induction l with
        | nil => intro is hm; exact hm
        | cons a l ihl =>
          intro is hm
          simp only [List.mapM_cons, bind, Except.bind] at hm ⊢
          cases ha : L.infoF f1 a with
          | error err => rw [ha] at hm; cases hm
          | ok ia =>
            rw [ha] at hm; rw [infoF_mono L hle' ha]
            cases hl : l.mapM (L.infoF f1) with
            | error err => rw [hl] at hm; cases hm
            | ok il => rw [hl] at hm; rw [ihl il hl]; exact hm
      cases hfs : fs.mapM (L.infoF f1) with
      | error err => rw [hfs] at h; cases h
      | ok is => rw [hfs] at h; rw [hmap fs is hfs]; exact h
    | named nm =>
      unfold Layout.infoF at h ⊢
      dsimp only at h ⊢
      cases hlu : L.types.lookup nm with
      | none => simp [hlu] at h
      | some t' =>
        simp only [hlu] at h ⊢
        exact infoF_mono L hle' h
  | _ + 1, 0, _, _, hle, _ => by omega

theorem infoF_det (L : Layout) {f1 f2 : Nat} {ty : Ty} {i1 i2 : Info}
    (h1 : L.infoF f1 ty = .ok i1) (h2 : L.infoF f2 ty = .ok i2) : i1 = i2 := by
  by_cases hle : f1 ≤ f2
  · have := infoF_mono L hle h1; rw [this] at h2; exact Except.ok.inj h2
  · have := infoF_mono L (Nat.le_of_not_le hle) h2; rw [this] at h1; exact (Except.ok.inj h1).symm

theorem infoF_resolve_eq (L : Layout) {f : Nat} {ty : Ty} {i : Info}
    (h : L.infoF (f + 1) ty = .ok i) :
    ∃ f', L.infoF f' (L.resolve ty) = .ok i := by
  cases ty with
  | named nm =>
    unfold Layout.infoF at h; dsimp only at h
    cases hlu : L.types.lookup nm with
    | none => simp [hlu] at h
    | some t' =>
      simp only [hlu] at h
      exact ⟨f, by simpa [Layout.resolve, hlu] using h⟩
  | _ => exact ⟨f + 1, by simpa [Layout.resolve] using h⟩

theorem info_det_resolve (L : Layout) {ty : Ty} {i1 i2 : Info}
    (h1 : L.info ty = .ok i1) (h2 : L.info (L.resolve ty) = .ok i2) : i1 = i2 := by
  obtain ⟨f', hf'⟩ := infoF_resolve_eq L h1
  exact infoF_det L hf' h2

theorem info_size_int (L : Layout) {ty : Ty} {w : Nat} {ti : Info}
    (hres : L.resolve ty = .int w) (hinfo : L.info ty = .ok ti) :
    ti.size = (w + 7) / 8 := by
  obtain ⟨f', hf'⟩ := infoF_resolve_eq L hinfo
  rw [hres] at hf'
  cases f' with
  | zero => simp [Layout.infoF] at hf'
  | succ f' => simp [Layout.infoF] at hf'; cases hf'; rfl

theorem info_size_float (L : Layout) {ty : Ty} {k : FKind} {ti : Info}
    (hres : L.resolve ty = .float k) (hinfo : L.info ty = .ok ti) :
    ti.size = k.bits / 8 := by
  obtain ⟨f', hf'⟩ := infoF_resolve_eq L hinfo
  rw [hres] at hf'
  cases f' with
  | zero => simp [Layout.infoF] at hf'
  | succ f' => simp [Layout.infoF] at hf'; cases hf'; rfl

theorem info_size_vec (L : Layout) {ty e : Ty} {n : Nat} {ti ei : Info}
    (hres : L.resolve ty = .vec n e) (hne : L.resolve e ≠ .int 1)
    (hinfo : L.info ty = .ok ti) (hei : L.info e = .ok ei) :
    ti.size = ei.size * n := by
  obtain ⟨f', hf'⟩ := infoF_resolve_eq L hinfo
  rw [hres] at hf'
  cases f' with
  | zero => simp [Layout.infoF] at hf'
  | succ f' =>
    unfold Layout.infoF at hf'; dsimp only at hf'
    have hei' : ∃ fe, L.infoF fe (L.resolve e) = .ok ei := infoF_resolve_eq L hei
    obtain ⟨fe, hfe⟩ := hei'
    cases hre : L.resolve e with
    | int w =>
      rw [hre] at hne hfe
      cases w with
      | succ m =>
        cases m with
        | zero => exact absurd rfl hne
        | succ m' =>
          simp only [hre, bind, Except.bind] at hf'
          cases hsub : L.infoF f' (.int (m' + 2)) with
          | error err => rw [hsub] at hf'; cases hf'
          | ok sub =>
            rw [hsub] at hf'; cases hf'
            have := infoF_det L hsub hfe; subst this; rfl
      | zero =>
        simp only [hre, bind, Except.bind] at hf'
        cases hsub : L.infoF f' (.int 0) with
        | error err => rw [hsub] at hf'; cases hf'
        | ok sub =>
          rw [hsub] at hf'; cases hf'
          have := infoF_det L hsub hfe; subst this; rfl
    | _ =>
      rw [hre] at hfe
      simp only [hre, bind, Except.bind] at hf'
      cases hsub : L.infoF f' _ with
      | error err => rw [hsub] at hf'; cases hf'
      | ok sub =>
        rw [hsub] at hf'; cases hf'
        have := infoF_det L hsub hfe; subst this; rfl

theorem info_size_arr (L : Layout) {ty e : Ty} {n : Nat} {ti ei : Info}
    (hres : L.resolve ty = .arr n e) (hinfo : L.info ty = .ok ti) (hei : L.info e = .ok ei) :
    ti.size = ei.alloc * n := by
  obtain ⟨f', hf'⟩ := infoF_resolve_eq L hinfo
  rw [hres] at hf'
  cases f' with
  | zero => simp [Layout.infoF] at hf'
  | succ f' =>
    unfold Layout.infoF at hf'; simp only [bind, Except.bind] at hf'
    cases hsub : L.infoF f' e with
    | error err => rw [hsub] at hf'; cases hf'
    | ok sub =>
      rw [hsub] at hf'; cases hf'
      have := infoF_det L hsub hei; subst this; rfl

theorem codecSize_ok (L : Layout) (ftz : Bool) {ty : Ty} {n : Nat}
    (h : codecSize L ty = some n) :
    0 < n ∧ (∃ ti, L.info ty = .ok ti ∧ ti.size = n) ∧
    (Concrete.codec L ftz).size ty = n := by
  unfold codecSize at h
  split at h
  · cases hi : L.info ty with
    | error err => rw [hi] at h; cases h
    | ok ti =>
      rw [hi] at h; dsimp only at h
      split at h
      · rename_i hpos
        simp only [Option.some.injEq] at h; subst h
        refine ⟨by omega, ⟨ti, rfl, rfl⟩, ?_⟩
        simp only [Concrete.codec, Concrete.size, hi]; rfl
      · cases h
  · cases h

/-! ## Byte array helpers -/

private theorem nat_foldM_of_range {α : Type} {n : Nat} {f : (i : Nat) → i < n → α → R α}
    {g : α → Nat → R α} (hfg : ∀ i (hi : i < n) a, f i hi a = g a i) (a0 : α) :
    n.foldM f a0 = (List.range n).foldlM g a0 := by
  have helper : ∀ (L : (j : Nat) → j ≤ n → α → R α),
      (∀ h a, L 0 h a = .ok a) →
      (∀ j (h : j + 1 ≤ n) a, L (j + 1) h a = f (n - j - 1) (by omega) a >>= L j (by omega)) →
      ∀ j (hj : j ≤ n) (a : α),
        L j hj a = ((List.range n).drop (n - j)).foldlM g a := by
    intro L hL0 hLs j
    induction j with
    | zero =>
      intro hj a
      rw [hL0 hj a, Nat.sub_zero, List.drop_of_length_le (by simp)]; rfl
    | succ j ih =>
      intro hj a
      have hdrop : (List.range n).drop (n - (j + 1)) = (n - j - 1) :: (List.range n).drop (n - j) := by
        rw [List.drop_eq_getElem_cons (by simp; omega), List.getElem_range]
        have h1 : n - (j + 1) = n - j - 1 := by omega
        have h2 : n - (j + 1) + 1 = n - j := by omega
        rw [h1, show n - j - 1 + 1 = n - j by omega]
      rw [hLs j hj a, hdrop, List.foldlM_cons, hfg]
      cases hga : g a (n - j - 1) with
      | error e => rfl
      | ok a' => exact ih (by omega) a'
  unfold Nat.foldM
  simpa using helper _ (fun _ _ => rfl) (fun _ _ _ => rfl) n (Nat.le_refl n) a0

theorem copyArgs_size (dst src : Array Arg) (off : Nat) :
    (copyArgs dst src off).size = dst.size := by
  unfold copyArgs
  have hgen : ∀ (l : List Nat) (a : Array Arg),
      (l.foldl (fun a i => a.set! (off + i) src[i]!) a).size = a.size := by
    intro l; induction l with
    | nil => intro a; rfl
    | cons i l ih =>
      intro a; rw [List.foldl_cons, ih, Array.set!, Array.size_setIfInBounds]
  exact hgen (List.range src.size) dst

theorem copyArgs_getElem! (dst src : Array Arg) (off : Nat) :
    ∀ j, j < dst.size →
      (copyArgs dst src off)[j]! =
        if off ≤ j ∧ j < off + src.size then src[j - off]! else dst[j]! := by
  unfold copyArgs
  have hgen : ∀ (m : Nat) (hm : m ≤ src.size) (j : Nat) (hj : j < dst.size),
      ((List.range m).foldl (fun a i => a.set! (off + i) src[i]!) dst)[j]! =
        if off ≤ j ∧ j < off + m then src[j - off]! else dst[j]! := by
    intro m
    induction m with
    | zero =>
      intro _ j _
      have hnot : ¬ (off ≤ j ∧ j < off + 0) := by omega
      simp only [List.range_zero, List.foldl_nil, ite_eq_right hnot]
    | succ m ih =>
      intro hm j hj
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      generalize ha : (List.range m).foldl (fun a i => a.set! (off + i) src[i]!) dst = a
      have hsz : a.size = dst.size := by
        rw [← ha]
        have h1 : ∀ (l : List Nat) (x : Array Arg),
            (l.foldl (fun x i => x.set! (off + i) src[i]!) x).size = x.size := by
          intro l; induction l with
          | nil => intro _; rfl
          | cons _ _ ih' => intro _; rw [List.foldl_cons, ih', Array.set!, Array.size_setIfInBounds]
        exact h1 _ _
      by_cases heq : j = off + m
      · subst heq
        have hj' : off + m < (a.set! (off + m) src[m]!).size := by
          rw [Array.set!, Array.size_setIfInBounds, hsz]; exact hj
        rw [getElem!_pos _ (off + m) hj']
        have hcond : off ≤ off + m ∧ off + m < off + (m + 1) := ⟨Nat.le_add_right _ _, by omega⟩
        rw [ite_eq_left hcond, Nat.add_sub_cancel_left]
        simp only [Array.set!, Array.getElem_setIfInBounds_self]
      · have hne : off + m ≠ j := fun h => heq h.symm
        have hj' : j < (a.set! (off + m) src[m]!).size := by
          rw [Array.set!, Array.size_setIfInBounds, hsz]; exact hj
        rw [getElem!_pos _ j hj']
        have hget : (a.set! (off + m) src[m]!)[j]'hj' = a[j]'(by omega) := by
          simp only [Array.set!, Array.getElem_setIfInBounds_ne (by omega : j < a.size) hne]
        rw [hget, ← getElem!_pos a j (by omega), ← ha, ih (by omega) j hj]
        by_cases h1 : off ≤ j ∧ j < off + m
        · have h2 : off ≤ j ∧ j < off + (m + 1) := ⟨h1.1, by omega⟩
          simp [h1, h2]
        · have h2 : ¬ (off ≤ j ∧ j < off + (m + 1)) := by omega
          simp [h1, h2]
  exact hgen src.size (Nat.le_refl _)

theorem anyEq_ne_of_range (s : ByteArray) (o n : Nat) (c : UInt8)
    (h : ∀ j, o ≤ j → j < o + n → s.get! j ≠ c) : anyEq s o c n = false := by
  induction n generalizing o with
  | zero => rfl
  | succ n ih =>
    simp only [anyEq]
    have hne : (s.get! o == c) = false := by simp [h o (Nat.le_refl _) (by omega)]
    rw [hne]; exact ih (o + 1) (fun j hj1 hj2 => h j (by omega) (by omega))

theorem anyEq_ne_of_all (s : ByteArray) (o n : Nat) (c : UInt8) (hc0 : c ≠ 0)
    (h : ∀ j < s.size, s.get! j ≠ c) : anyEq s o c n = false := by
  induction n generalizing o with
  | zero => rfl
  | succ n ih =>
    simp only [anyEq]
    have hne : (s.get! o == c) = false := by
      by_cases hlt : o < s.size
      · simp [h o hlt]
      · have h0 : s.get! o = 0 := by
          rw [get!_eq_data, getElem!_def]
          have hge : s.data.size ≤ o := by
            change s.data.size ≤ o
            have : ¬ o < s.data.size := hlt
            omega
          rw [Array.getElem?_eq_none hge]; rfl
        rw [h0]; simp [hc0.symm]
    rw [hne]; exact ih (o + 1)

private theorem getLE_eq_leL_aux (d : ByteArray) :
    ∀ (n o : Nat), n ≤ 8 →
      (getLE d o n).toNat = leL ((List.range n).map fun i => (d.get! (o + i)).toNat)
  | 0, o, _ => by simp [getLE, leL]
  | n + 1, o, hn => by
    simp only [getLE]
    have hih := getLE_eq_leL_aux d n (o + 1) (by omega)
    have hbd : ∀ (l : List Nat), (∀ x ∈ l, x < 256) → leL l < 2 ^ (8 * l.length) := by
      intro l; induction l with
      | nil => intro _; simp [leL]
      | cons x l ihl =>
        intro hx
        have h1 := hx x (.head _)
        have h2 := ihl fun y hy => hx y (.tail _ hy)
        simp only [leL, List.length_cons, Nat.mul_add, Nat.mul_one, Nat.pow_add]
        have hle : leL l * 256 + 256 ≤ 2 ^ (8 * l.length) * 256 := by
          have := Nat.mul_le_mul_right 256 (Nat.succ_le_of_lt h2)
          rwa [Nat.succ_mul] at this
        omega
    have hlt_sub : (getLE d (o + 1) n).toNat < 2 ^ (8 * n) := by
      rw [hih]
      have := hbd ((List.range n).map fun i => (d.get! (o + 1 + i)).toNat) (by
        intro x hx; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx; exact (d.get! _).toNat_lt)
      simpa using this
    have hp : 2 ^ (8 * n) ≤ 2 ^ 56 := Nat.pow_le_pow_right (by omega) (by omega)
    have hb0 : (d.get! o).toNat < 256 := (d.get! o).toNat_lt
    have h256 : (256 : UInt64).toNat = 256 := rfl
    have hpow64 : (2 : Nat) ^ 64 = 2 ^ 56 * 256 := by decide
    have hlt1 : (getLE d (o + 1) n).toNat * 256 < 2 ^ 64 := by
      have := Nat.mul_le_mul_right 256 (Nat.succ_le_of_lt (Nat.lt_of_lt_of_le hlt_sub hp))
      rw [Nat.succ_mul] at this; omega
    have hlt2 : (d.get! o).toNat + (getLE d (o + 1) n).toNat * 256 < 2 ^ 64 := by
      have := Nat.mul_le_mul_right 256 (Nat.succ_le_of_lt (Nat.lt_of_lt_of_le hlt_sub hp))
      rw [Nat.succ_mul] at this; omega
    rw [UInt64.toNat_add, UInt64.toNat_mul, UInt8.toNat_toUInt64, h256,
      Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2, hih, List.range_succ_eq_map,
      List.map_cons, List.map_map, Nat.add_zero, leL, Nat.mul_comm 256]
    congr 2; congr 1
    apply List.ext_getElem (by simp)
    intro i h1 h2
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
      rw [Nat.add_zero, get!_putLE_out _ _ _ _ _ (by omega), get!_set!,
        ite_eq_left (by omega)]
      simp [UInt64.toNat_toUInt8]
    | succ j =>
      rw [show o + (j + 1) = (o + 1) + j by omega]
      rw [ih (d.set! o x.toUInt8) (o + 1) (x / 256) j (by omega) (by rw [size_set!]; omega)]
      rw [UInt64.toNat_div, show (256 : UInt64).toNat = 256 from rfl,
        Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
      congr 2; rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm]

/-! ## `decodeBytesF` / `decodeBytes` soundness -/

/-- Symbolic byte decoding simulates `Layout.readF` at arbitrary offset `off`. -/
theorem decodeBytesF_ok (L : Layout) : ∀ (fuel : Nat) (ty : Ty) (bs : Array Arg) (off : Nat)
    {d d' : Dag} {sv : SV},
    (decodeBytesF L fuel ty bs off).run d = .ok (sv, d') →
    d.Sub d' ∧ ∀ (V : Nat → PBV) (m0 mf : Group.Loc → UInt8), d'.Cons V m0 mf →
      ∀ (base : Nat) (dB sB : ByteArray),
        (∀ i < bs.size, (dB.get! (base + i)).toNat = (bs[i]!.val V 8).toNat) →
        (∀ i < bs.size, sB.get! (base + i) ≠ stPoison ∧ sB.get! (base + i) ≠ stUndef) →
        ∃ v, L.readF fuel ty dB sB (base + off) = .ok v ∧ SVOK V sv v
  | 0, _, _, _, _, _, _, h => (DM.throw_ok h).elim
  | fuel + 1, ty, bs, off, d, d', sv, h => by
    unfold decodeBytesF at h
    cases hres : L.resolve ty with
    | int w =>
      rw [hres] at h; dsimp only at h
      cases hokw : okW w with
      | false =>
        simp only [hokw, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨_, _, h1, _⟩ := DM.bind_ok h
        exact (DM.throw_ok h1).elim
      | true =>
        simp only [hokw, ↓reduceIte, bind, pure_bind] at h
        have hokw' := hokw
        simp only [okW, Bool.and_eq_true, decide_eq_true_eq] at hokw'
        obtain ⟨hw0, hw64⟩ := hokw'
        let n := (w + 7) / 8
        have hn_pos : 0 < n := by omega
        have hn8 : n ≤ 8 := by omega
        cases hfit : decide (off + n ≤ bs.size) with
        | false =>
          have hnf : ¬ (off + n ≤ bs.size) := of_decide_eq_false hfit
          simp only [n] at hnf
          simp only [hnf, ↓reduceIte] at h
          obtain ⟨_, _, h1, _⟩ := DM.bind_ok h
          exact (DM.throw_ok h1).elim
        | true =>
          have hfit' : off + n ≤ bs.size := of_decide_eq_true hfit
          have hfit_raw : off + (w + 7) / 8 ≤ bs.size := hfit'
          simp only [hfit_raw, ↓reduceIte, bind, pure_bind] at h
          obtain ⟨raw, d1, h1, h2⟩ := DM.bind_ok h
          obtain ⟨ext, d2, h3, h4⟩ := DM.bind_ok h2
          obtain ⟨rfl, rfl⟩ := DM.pure_ok h4
          obtain ⟨s1, v1⟩ := concatBytes_val (by rw [Array.size_map, Array.size_range]; exact hn_pos) h1
          obtain ⟨s2, v2⟩ := extract_val (DM.dm_ok h3)
          refine ⟨s1.trans s2, fun V m0 mf hc base dB sB hbytes hst => ?_⟩
          have e1 := v1 V m0 mf (hc.mono s2)
          have e2 := v2 V m0 mf hc
          have hle_eq : (getLE dB (base + off) n).toNat = (raw.val V (8 * n)).toNat := by
            rw [getLE_eq_leL_aux dB n (base + off) hn8]
            have hszArr : ((Array.range n).map fun i => bs.getD (off + i) (.imm 0)).size = n := by
              rw [Array.size_map, Array.size_range]
            rw [hszArr] at e1
            rw [e1, vals8]
            congr 1
            rw [Array.toList_map, Array.toList_range, List.map_map]
            apply List.ext_getElem (by rw [List.length_map, List.length_map, List.length_range])
            intro i h1' h2'
            simp only [List.getElem_map, List.getElem_range, Function.comp]
            have hi : i < n := by simp at h2'; exact h2'
            have hlt : off + i < bs.size := by omega
            rw [Nat.add_assoc, hbytes (off + i) hlt, Array.getD_eq_getD_getElem?,
              Array.getElem?_eq_getElem hlt, Option.getD_some, getElem!_pos bs (off + i) hlt]
          have hpo : anyEq sB (base + off) stPoison n = false := by
            apply anyEq_ne_of_range sB (base + off) n stPoison
            intro j hj1 hj2
            have := (hst (j - base) (by omega)).1
            rwa [show base + (j - base) = j by omega] at this
          have hud : anyEq sB (base + off) stUndef n = false := by
            apply anyEq_ne_of_range sB (base + off) n stUndef
            intro j hj1 hj2
            have := (hst (j - base) (by omega)).2
            rwa [show base + (j - base) = j by omega] at this
          refine ⟨.int w (getLE dB (base + off) n &&& mask w), ?_, ?_⟩
          · conv => lhs; unfold Layout.readF
            simp only [hres, leafSize, show (w + 7) / 8 = n from rfl, hpo, hud,
              Bool.false_eq_true, ↓reduceIte, readLeaf, hw64]; rfl
          · show Val.int w (getLE dB (base + off) n &&& mask w) = Val.int w (Int.u64 (ext.val V w))
            congr 1; apply UInt64.toNat_inj.mp
            rw [Sem.toNat_and_mask _ _ hw64, hle_eq, u64_toNat hw64, e2,
              BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
    | float k =>
      rw [hres] at h; dsimp only at h
      cases hkd : (k == .double) with
      | true =>
        simp only [hkd, ↓reduceIte] at h
        obtain ⟨_, _, h1, _⟩ := DM.bind_ok h
        exact (DM.throw_ok h1).elim
      | false =>
        simp only [hkd, Bool.false_eq_true, ↓reduceIte, bind, pure_bind] at h
        let n := k.bits / 8
        have hn_pos : 0 < n := by cases k <;> simp_all [FKind.bits, n]
        have hn8 : n ≤ 8 := by cases k <;> decide
        have hk8 : 8 * n = k.bits := by cases k <;> rfl
        have hk64 : k.bits ≤ 64 := fkind_bits_le k
        cases hfit : decide (off + n ≤ bs.size) with
        | false =>
          have hnf : ¬ (off + n ≤ bs.size) := of_decide_eq_false hfit
          simp only [n] at hnf
          simp only [hnf, ↓reduceIte] at h
          obtain ⟨_, _, h1, _⟩ := DM.bind_ok h
          exact (DM.throw_ok h1).elim
        | true =>
          have hfit' : off + n ≤ bs.size := of_decide_eq_true hfit
          have hfit_raw : off + k.bits / 8 ≤ bs.size := hfit'
          simp only [hfit_raw, ↓reduceIte, bind, pure_bind] at h
          obtain ⟨raw, d1, h1, h2⟩ := DM.bind_ok h
          obtain ⟨rfl, rfl⟩ := DM.pure_ok h2
          obtain ⟨s1, v1⟩ := concatBytes_val (by rw [Array.size_map, Array.size_range]; exact hn_pos) h1
          refine ⟨s1, fun V m0 mf hc base dB sB hbytes hst => ?_⟩
          have e1 := v1 V m0 mf hc
          have hle_eq : (getLE dB (base + off) n).toNat = (raw.val V k.bits).toNat := by
            have hszArr : ((Array.range n).map fun i => bs.getD (off + i) (.imm 0)).size = n := by
              rw [Array.size_map, Array.size_range]
            rw [hszArr] at e1
            rw [← hk8, getLE_eq_leL_aux dB n (base + off) hn8, e1, vals8]
            congr 1
            rw [Array.toList_map, Array.toList_range, List.map_map]
            apply List.ext_getElem (by rw [List.length_map, List.length_map, List.length_range])
            intro i h1' h2'
            simp only [List.getElem_map, List.getElem_range, Function.comp]
            have hi : i < n := by simp at h2'; exact h2'
            have hlt : off + i < bs.size := by omega
            rw [Nat.add_assoc, hbytes (off + i) hlt, Array.getD_eq_getD_getElem?,
              Array.getElem?_eq_getElem hlt, Option.getD_some, getElem!_pos bs (off + i) hlt]
          have hpo : anyEq sB (base + off) stPoison n = false := by
            apply anyEq_ne_of_range sB (base + off) n stPoison
            intro j hj1 hj2
            have := (hst (j - base) (by omega)).1
            rwa [show base + (j - base) = j by omega] at this
          have hud : anyEq sB (base + off) stUndef n = false := by
            apply anyEq_ne_of_range sB (base + off) n stUndef
            intro j hj1 hj2
            have := (hst (j - base) (by omega)).2
            rwa [show base + (j - base) = j by omega] at this
          refine ⟨.flt k (getLE dB (base + off) n), ?_, ?_⟩
          · conv => lhs; unfold Layout.readF
            simp only [hres, leafSize, show k.bits / 8 = n from rfl, hpo, hud,
              Bool.false_eq_true, ↓reduceIte, readLeaf]; rfl
          · show Val.flt k (getLE dB (base + off) n) = Val.flt k (Int.u64 (raw.val V k.bits))
            congr 1; apply UInt64.toNat_inj.mp
            rw [hle_eq, u64_toNat hk64]
    | vec n e =>
      rw [hres] at h; dsimp only at h
      have hne1 : L.resolve e ≠ .int 1 := by
        intro he1; rw [he1] at h; exact DM.throw_ok h
      have hvec_body : (do
          let .ok ei := L.info e | throw "load: vector element layout"
          let es ← (List.range n).mapM fun i => decodeBytesF L fuel e bs (off + i * ei.size)
          pure (SV.vec es)).run d = .ok (sv, d') := by
        cases hre : L.resolve e with
        | int w =>
          cases w with
          | succ m =>
            cases m with
            | zero => exact absurd hre hne1
            | succ m' => rw [hre] at h; exact h
          | zero => rw [hre] at h; exact h
        | _ => rw [hre] at h; exact h
      cases hei : L.info e with
      | error err => rw [hei] at hvec_body; exact (DM.throw_ok hvec_body).elim
      | ok ei =>
        rw [hei] at hvec_body; dsimp only at hvec_body
        obtain ⟨es, d1, h1, h2⟩ := DM.bind_ok hvec_body
        obtain ⟨rfl, rfl⟩ := DM.pure_ok h2
        obtain ⟨s1, hlen, hall⟩ := DM.mapM_ok
          (fun i ev dd => ∀ (V : Nat → PBV) (m0 mf : Group.Loc → UInt8), dd.Cons V m0 mf →
            ∀ (base : Nat) (dB sB : ByteArray),
              (∀ j < bs.size, (dB.get! (base + j)).toNat = (bs[j]!.val V 8).toNat) →
              (∀ j < bs.size, sB.get! (base + j) ≠ stPoison ∧ sB.get! (base + j) ≠ stUndef) →
              ∃ v, L.readF fuel e dB sB (base + (off + i * ei.size)) = .ok v ∧ SVOK V ev v)
          (fun i dd ev dd' hm => decodeBytesF_ok L fuel e bs (off + i * ei.size) hm)
          (fun _ _ _ _ hp hsub V m0 mf hc => hp V m0 mf (hc.mono hsub))
          (List.range n) d es d' h1
        refine ⟨s1, fun V m0 mf hc base dB sB hbytes hst => ?_⟩
        have hlen' : es.length = n := by simpa using hlen
        have hstep : ∀ i (hi : i < n), ∃ v,
            L.readF fuel e dB sB (base + off + i * ei.size) = .ok v ∧ SVOK V (es[i]'(by omega)) v := by
          intro i hi
          have := hall i (by omega) (by simpa using hi) V m0 mf hc base dB sB hbytes hst
          rw [Nat.add_assoc]; simpa using this
        have hmap : ∀ (l : List Nat) (hin : ∀ i ∈ l, i < n),
            ∃ vs : List Val, vs.length = l.length ∧
              l.mapM (fun i => L.readF fuel e dB sB (base + off + i * ei.size)) = .ok vs ∧
              ∀ k (h1 : k < l.length) (h2 : k < vs.length),
                SVOK V (es[l[k]]'(by have := hin l[k] (List.getElem_mem h1); omega)) vs[k] := by
          intro l; induction l with
          | nil => intro _; exact ⟨[], rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
          | cons i l ihl =>
            intro hin
            obtain ⟨vi, hri, hoki⟩ := hstep i (hin i (.head _))
            obtain ⟨vs, hvlen, hml, hrest⟩ := ihl fun x hx => hin x (.tail _ hx)
            refine ⟨vi :: vs, by simp [hvlen], by simp only [List.mapM_cons, hri, hml, bind, Except.bind, pure, Except.pure], fun k h1 h2 => ?_⟩
            cases k with
            | zero => exact hoki
            | succ k => exact hrest k (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)
        obtain ⟨vs, hvlen, hml, hrest⟩ := hmap (List.range n) (fun i hi => List.mem_range.mp hi)
        refine ⟨.vec vs.toArray, ?_, ?_⟩
        · conv => lhs; unfold Layout.readF
          simp only [hres]
          have hread_body : (do
              let st := (← L.info e).size
              let es' ← (Array.range n).mapM fun i => L.readF fuel e dB sB (base + off + i * st)
              pure (Val.vec es')) = .ok (Val.vec vs.toArray) := by
            simp only [hei, bind, Except.bind, Array.mapM_eq_mapM_toList, Array.toList_range, hml, pure, Except.pure]; rfl
          cases hre : L.resolve e with
          | int w =>
            cases w with
            | succ m =>
              cases m with
              | zero => exact absurd hre hne1
              | succ m' => exact hread_body
            | zero => exact hread_body
          | _ => exact hread_body
        · show SVsOK V es vs.toArray.toList
          rw [List.toList_toArray]
          refine svsOK_of_getElem (by simp at hvlen; omega) fun i h1 h2 => ?_
          have h1' := hrest i (by simp; omega) h2
          simp only [List.getElem_range] at h1'; exact h1'
    | arr n e =>
      rw [hres] at h; dsimp only at h
      cases hei : L.info e with
      | error err => rw [hei] at h; exact (DM.throw_ok h).elim
      | ok ei =>
        rw [hei] at h; dsimp only at h
        obtain ⟨es, d1, h1, h2⟩ := DM.bind_ok h
        obtain ⟨rfl, rfl⟩ := DM.pure_ok h2
        obtain ⟨s1, hlen, hall⟩ := DM.mapM_ok
          (fun i ev dd => ∀ (V : Nat → PBV) (m0 mf : Group.Loc → UInt8), dd.Cons V m0 mf →
            ∀ (base : Nat) (dB sB : ByteArray),
              (∀ j < bs.size, (dB.get! (base + j)).toNat = (bs[j]!.val V 8).toNat) →
              (∀ j < bs.size, sB.get! (base + j) ≠ stPoison ∧ sB.get! (base + j) ≠ stUndef) →
              ∃ v, L.readF fuel e dB sB (base + (off + i * ei.alloc)) = .ok v ∧ SVOK V ev v)
          (fun i dd ev dd' hm => decodeBytesF_ok L fuel e bs (off + i * ei.alloc) hm)
          (fun _ _ _ _ hp hsub V m0 mf hc => hp V m0 mf (hc.mono hsub))
          (List.range n) d es d' h1
        refine ⟨s1, fun V m0 mf hc base dB sB hbytes hst => ?_⟩
        have hlen' : es.length = n := by simpa using hlen
        have hstep : ∀ i (hi : i < n), ∃ v,
            L.readF fuel e dB sB (base + off + i * ei.alloc) = .ok v ∧ SVOK V (es[i]'(by omega)) v := by
          intro i hi
          have := hall i (by omega) (by simpa using hi) V m0 mf hc base dB sB hbytes hst
          rw [Nat.add_assoc]; simpa using this
        have hmap : ∀ (l : List Nat) (hin : ∀ i ∈ l, i < n),
            ∃ vs : List Val, vs.length = l.length ∧
              l.mapM (fun i => L.readF fuel e dB sB (base + off + i * ei.alloc)) = .ok vs ∧
              ∀ k (h1 : k < l.length) (h2 : k < vs.length),
                SVOK V (es[l[k]]'(by have := hin l[k] (List.getElem_mem h1); omega)) vs[k] := by
          intro l; induction l with
          | nil => intro _; exact ⟨[], rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
          | cons i l ihl =>
            intro hin
            obtain ⟨vi, hri, hoki⟩ := hstep i (hin i (.head _))
            obtain ⟨vs, hvlen, hml, hrest⟩ := ihl fun x hx => hin x (.tail _ hx)
            refine ⟨vi :: vs, by simp [hvlen], by simp only [List.mapM_cons, hri, hml, bind, Except.bind, pure, Except.pure], fun k h1 h2 => ?_⟩
            cases k with
            | zero => exact hoki
            | succ k => exact hrest k (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)
        obtain ⟨vs, hvlen, hml, hrest⟩ := hmap (List.range n) (fun i hi => List.mem_range.mp hi)
        refine ⟨.agg vs.toArray, ?_, ?_⟩
        · conv => lhs; unfold Layout.readF
          simp only [hres, hei, bind, Except.bind, Array.mapM_eq_mapM_toList, Array.toList_range, hml, pure, Except.pure]; rfl
        · show SVsOK V es vs.toArray.toList
          rw [List.toList_toArray]
          refine svsOK_of_getElem (by simp at hvlen; omega) fun i h1 h2 => ?_
          have h1' := hrest i (by simp; omega) h2
          simp only [List.getElem_range] at h1'; exact h1'
    | struct fs packed =>
      rw [hres] at h; dsimp only at h
      cases hoffs : L.fieldOffsets fs packed with
      | error err => rw [hoffs] at h; exact (DM.throw_ok h).elim
      | ok offs =>
        rw [hoffs] at h; dsimp only at h
        obtain ⟨es, d1, h1, h2⟩ := DM.bind_ok h
        obtain ⟨rfl, rfl⟩ := DM.pure_ok h2
        obtain ⟨s1, hlen, hall⟩ := DM.mapM_ok
          (fun (p : Ty × Nat) ev dd => ∀ (V : Nat → PBV) (m0 mf : Group.Loc → UInt8), dd.Cons V m0 mf →
            ∀ (base : Nat) (dB sB : ByteArray),
              (∀ j < bs.size, (dB.get! (base + j)).toNat = (bs[j]!.val V 8).toNat) →
              (∀ j < bs.size, sB.get! (base + j) ≠ stPoison ∧ sB.get! (base + j) ≠ stUndef) →
              ∃ v, L.readF fuel p.1 dB sB (base + (off + p.2)) = .ok v ∧ SVOK V ev v)
          (fun p dd ev dd' hm => decodeBytesF_ok L fuel p.1 bs (off + p.2) hm)
          (fun _ _ _ _ hp hsub V m0 mf hc => hp V m0 mf (hc.mono hsub))
          (fs.zip offs) d es d' h1
        refine ⟨s1, fun V m0 mf hc base dB sB hbytes hst => ?_⟩
        have hmap : ∀ (l : List (Ty × Nat)) (els : List SV),
            els.length = l.length →
            (∀ k (h1 : k < els.length) (h2 : k < l.length),
              ∃ v, L.readF fuel l[k].1 dB sB (base + off + l[k].2) = .ok v ∧ SVOK V els[k] v) →
            ∃ vs : List Val, l.mapM (fun (f, fo) => L.readF fuel f dB sB (base + off + fo)) = .ok vs ∧
              SVsOK V els vs := by
          intro l; induction l with
          | nil =>
            intro els hl _
            cases els with
            | nil => exact ⟨[], rfl, trivial⟩
            | cons _ _ => simp at hl
          | cons p l ihl =>
            intro els hl hp
            cases els with
            | nil => simp at hl
            | cons e1 els =>
              obtain ⟨v1, hr1, hok1⟩ := hp 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
              simp only [List.getElem_cons_zero] at hr1 hok1
              obtain ⟨vs, hml, hoks⟩ := ihl els (Nat.succ.inj hl) fun k h1 h2 =>
                hp (k + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)
              exact ⟨v1 :: vs, by simp only [List.mapM_cons, hr1, hml, bind, Except.bind, pure, Except.pure], ⟨hok1, hoks⟩⟩
        obtain ⟨vs, hml, hvsok⟩ := hmap (fs.zip offs) es hlen fun k h1 h2 => by
          rw [Nat.add_assoc]; exact hall k h1 h2 V m0 mf hc base dB sB hbytes hst
        refine ⟨.agg vs.toArray, ?_, ?_⟩
        · conv => lhs; unfold Layout.readF
          simp only [hres, hoffs, bind, Except.bind, hml, pure, Except.pure]
        · show SVsOK V es vs.toArray.toList
          rwa [List.toList_toArray]
    | void | ptr _ _ | label | metadata | named _ | func _ _ =>
      rw [hres] at h; exact (DM.throw_ok h).elim

/-- Symbolic `decodeBytes` simulates `Layout.decode` at any byte offset `base` (private `Mem.load`). -/
theorem decodeBytes_ok_mem_at (L : Layout) {ty : Ty} {bs : Array Arg} {d d' : Dag} {sv : SV}
    (h : (decodeBytes L ty bs).run d = .ok (sv, d')) :
    d.Sub d' ∧ ∀ (V : Nat → PBV) (m0 mf : Group.Loc → UInt8), d'.Cons V m0 mf →
      ∀ (base : Nat) (dB sB : ByteArray),
        (∀ i < bs.size, (dB.get! (base + i)).toNat = (bs[i]!.val V 8).toNat) →
        (∀ i < bs.size, sB.get! (base + i) ≠ stPoison ∧ sB.get! (base + i) ≠ stUndef) →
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
  refine ⟨hsub, fun V m0 mf hc dB sB hdSz hb hs => ?_⟩
  refine hok V m0 mf hc 0 dB sB (fun i hi => by simpa using hb i hi) (fun i hi => ?_)
  by_cases hlt : i < sB.size
  · simpa using hs i hlt
  · simp only [Nat.zero_add, ByteArray.get!, getElem!_def, ByteArray.size] at hlt ⊢
    rw [Array.getElem?_eq_none (by omega)]
    decide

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
  obtain ⟨v, hdv, hsv⟩ := hdec V m0 mf hc dB ⟨Array.replicate dB.size stInit⟩ hdSz hbytes (fun i hi => by
    simp only [ByteArray.get!, getElem!_def, ByteArray.size] at hi ⊢
    rw [Array.getElem?_eq_getElem hi, Array.getElem_replicate]; decide)
  refine ⟨v, ?_, hsv⟩
  simp only [Concrete.codec, Concrete.size] at hsz ⊢
  have hnotlt : ¬ (Concrete.size L ty < dB.size) := by
    simp only [Concrete.size] at hsz ⊢; omega
  simp only [Concrete.size] at hnotlt
  simp only [hnotlt, ↓reduceIte]
  exact hdv

/-! ## `encodeBytesF` / `encodeBytes` soundness -/

/-- Symbolic byte encoding simulates `Layout.writeF`, never introduces `stPoison`, and when
`isDenseF` holds marks every byte of `[off, off + ti.size)` as `stInit`. -/
theorem encodeBytesF_ok (L : Layout) : ∀ (fuel : Nat) (ty : Ty) (sv : SV) (dst : Array Arg) (off : Nat)
    {d d' : Dag} {dst' : Array Arg},
    (encodeBytesF L fuel ty sv dst off).run d = .ok (dst', d') →
    dst'.size = dst.size ∧ d.Sub d' ∧
    ∀ (V : Nat → PBV) (m0 mf : Group.Loc → UInt8), d'.Cons V m0 mf →
      ∀ (v : Val), SVOK V sv v →
      ∀ (dB sB : ByteArray), dB.size = dst.size → sB.size = dst.size →
        (∀ i < dst.size, (dB.get! i).toNat = (dst[i]!.val V 8).toNat) →
        (∀ i < dst.size, sB.get! i ≠ stPoison) →
        ∃ dB' sB', L.writeF fuel ty v dB sB off = .ok (dB', sB') ∧
          dB'.size = dst.size ∧ sB'.size = dst.size ∧
          (∀ i < dst.size, (dB'.get! i).toNat = (dst'[i]!.val V 8).toNat) ∧
          (∀ i < dst.size, sB'.get! i ≠ stPoison) ∧
          (∀ (ti : Info), isDenseF L fuel ty = true → L.info ty = .ok ti →
            (∀ j < dst.size, off ≤ j → j < off + ti.size → sB'.get! j = stInit) ∧
            (∀ j < dst.size, (j < off ∨ off + ti.size ≤ j) → sB'.get! j = sB.get! j))
  | 0, _, _, _, _, _, _, _, h => (DM.throw_ok h).elim
  | fuel + 1, ty, sv, dst, off, d, d', dst', h => by
    unfold encodeBytesF at h
    cases hres : L.resolve ty with
    | int w =>
      rw [hres] at h
      cases sv with
      | int w' x =>
        dsimp only at h
        cases hcond : (w == w' && okW w) with
        | false =>
          simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨_, _, h1, _⟩ := DM.bind_ok h
          exact (DM.throw_ok h1).elim
        | true =>
          simp only [hcond, ↓reduceIte, bind, pure_bind] at h
          simp only [Bool.and_eq_true, beq_iff_eq, okW, decide_eq_true_eq] at hcond
          obtain ⟨rfl, hw0, hw64⟩ := hcond
          let n := (w + 7) / 8
          obtain ⟨bs, d1, h1, h2⟩ := DM.bind_ok h
          obtain ⟨rfl, rfl⟩ := DM.pure_ok h2
          obtain ⟨hbsz, hs1, hv1⟩ := bytesOf_val h1
          refine ⟨copyArgs_size dst bs off, hs1, fun V m0 mf hc v hv dB sB hdSz hsSz hbytes hnp => ?_⟩
          have hv : v = .int w (Int.u64 (x.val V w)) := hv; subst hv
          have hm : (Int.u64 (x.val V w) &&& mask w).toNat = (x.val V w).toNat := by
            rw [Sem.toNat_and_mask _ _ hw64, u64_toNat hw64, Nat.mod_eq_of_lt (BitVec.isLt _)]
          refine ⟨putLE dB off (Int.u64 (x.val V w) &&& mask w) n, fill sB off stInit n, ?_,
            by rw [size_putLE, hdSz], by rw [size_fill, hsSz], ?_, ?_, ?_⟩
          · conv => lhs; unfold Layout.writeF
            simp only [hres, leafBits, hw64, ↓reduceIte]; rfl
          · intro i hi
            rw [copyArgs_getElem! dst bs off i hi]
            by_cases hin : off ≤ i ∧ i < off + bs.size
            · rw [ite_eq_left hin]
              have hput := putLE_get!_in dB off (Int.u64 (x.val V w) &&& mask w) n (i - off)
                (by omega) (by omega)
              rw [show off + (i - off) = i by omega, hm] at hput
              rw [hput, getElem!_pos bs (i - off) (by omega), hv1 V m0 mf hc (i - off) (by omega)]
            · rw [ite_eq_right hin]
              rw [get!_putLE_out dB off _ n i (by omega), hbytes i hi]
          · intro i hi
            rw [get!_fill]
            split
            · decide
            · exact hnp i hi
          · intro ti _ hinfo
            have htis := info_size_int L hres hinfo
            refine ⟨fun j hj h1 h2 => ?_, fun j hj hout => ?_⟩
            · rw [get!_fill, ite_eq_left (by omega)]
            · rw [get!_fill, ite_eq_right (by omega)]
      | _ => exact (DM.throw_ok h).elim
    | float k =>
      rw [hres] at h
      cases sv with
      | flt k' x =>
        dsimp only at h
        cases hcond : (k == k' && k != .double) with
        | false =>
          simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨_, _, h1, _⟩ := DM.bind_ok h
          exact (DM.throw_ok h1).elim
        | true =>
          simp only [hcond, ↓reduceIte, bind, pure_bind] at h
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hcond
          obtain ⟨hkeq, hnd⟩ := hcond
          cases fkind_beq hkeq
          let n := k.bits / 8
          have hk64 : k.bits ≤ 64 := fkind_bits_le k
          obtain ⟨bs, d1, h1, h2⟩ := DM.bind_ok h
          obtain ⟨rfl, rfl⟩ := DM.pure_ok h2
          obtain ⟨hbsz, hs1, hv1⟩ := bytesOf_val h1
          refine ⟨copyArgs_size dst bs off, hs1, fun V m0 mf hc v hv dB sB hdSz hsSz hbytes hnp => ?_⟩
          have hv : v = .flt k (Int.u64 (x.val V k.bits)) := hv; subst hv
          refine ⟨putLE dB off (Int.u64 (x.val V k.bits)) n, fill sB off stInit n, ?_,
            by rw [size_putLE, hdSz], by rw [size_fill, hsSz], ?_, ?_, ?_⟩
          · conv => lhs; unfold Layout.writeF
            simp only [hres, leafBits]; rfl
          · intro i hi
            rw [copyArgs_getElem! dst bs off i hi]
            by_cases hin : off ≤ i ∧ i < off + bs.size
            · rw [ite_eq_left hin]
              have hput := putLE_get!_in dB off (Int.u64 (x.val V k.bits)) n (i - off)
                (by omega) (by omega)
              rw [show off + (i - off) = i by omega, u64_toNat hk64] at hput
              rw [hput, getElem!_pos bs (i - off) (by omega), hv1 V m0 mf hc (i - off) (by omega)]
            · rw [ite_eq_right hin]
              rw [get!_putLE_out dB off _ n i (by omega), hbytes i hi]
          · intro i hi
            rw [get!_fill]
            split
            · decide
            · exact hnp i hi
          · intro ti _ hinfo
            have htis := info_size_float L hres hinfo
            refine ⟨fun j hj h1 h2 => ?_, fun j hj hout => ?_⟩
            · rw [get!_fill, ite_eq_left (by omega)]
            · rw [get!_fill, ite_eq_right (by omega)]
      | _ => exact (DM.throw_ok h).elim
    | vec n e =>
      rw [hres] at h
      cases sv with
      | vec es =>
        dsimp only at h
        have hne1 : L.resolve e ≠ .int 1 := by
          intro he1; rw [he1] at h; exact DM.throw_ok h
        have hvec_body : (do
            unless es.length == n do throw "store: vector length"
            let .ok ei := L.info e | throw "store: vector element layout"
            (List.range n).foldlM (fun acc i => encodeBytesF L fuel e es[i]! acc (off + i * ei.size)) dst).run d =
              .ok (dst', d') := by
          cases hre : L.resolve e with
          | int w =>
            cases w with
            | succ m =>
              cases m with
              | zero => exact absurd hre hne1
              | succ m' => rw [hre] at h; exact h
            | zero => rw [hre] at h; exact h
          | _ => rw [hre] at h; exact h
        cases hlen : (es.length == n) with
        | false =>
          simp only [hlen, Bool.false_eq_true, ↓reduceIte] at hvec_body
          obtain ⟨_, _, h1, _⟩ := DM.bind_ok hvec_body
          exact (DM.throw_ok h1).elim
        | true =>
          simp only [hlen, ↓reduceIte, bind, pure_bind] at hvec_body
          have hesLen : es.length = n := beq_iff_eq.mp hlen
          cases hei : L.info e with
          | error err => rw [hei] at hvec_body; exact (DM.throw_ok hvec_body).elim
          | ok ei =>
            rw [hei] at hvec_body; dsimp only at hvec_body
            have hfold := DM.foldlM_ok (List.range n)
              (fun xs acc dd => acc.size = dst.size ∧
                ∀ (V : Nat → PBV) (m0 mf : Group.Loc → UInt8), dd.Cons V m0 mf →
                ∀ (vs : Array Val), SVsOK V es vs.toList →
                ∀ (dB sB : ByteArray), dB.size = dst.size → sB.size = dst.size →
                  (∀ i < dst.size, (dB.get! i).toNat = (dst[i]!.val V 8).toNat) →
                  (∀ i < dst.size, sB.get! i ≠ stPoison) →
                  ∃ dB' sB',
                    (List.range xs.length).foldlM
                      (fun ds i => L.writeF fuel e vs[i]! ds.1 ds.2 (off + i * ei.size))
                      (dB, sB) = .ok (dB', sB') ∧
                    dB'.size = dst.size ∧ sB'.size = dst.size ∧
                    (∀ i < dst.size, (dB'.get! i).toNat = (acc[i]!.val V 8).toNat) ∧
                    (∀ i < dst.size, sB'.get! i ≠ stPoison) ∧
                    (isDenseF L fuel e = true →
                      (∀ j < dst.size, off ≤ j → j < off + xs.length * ei.size → sB'.get! j = stInit) ∧
                      (∀ j < dst.size, (j < off ∨ off + xs.length * ei.size ≤ j) → sB'.get! j = sB.get! j)))
              (fun xs i rest acc dd acc1 dd1 hxs hinv hstep => by
                have hi_eq := range_elem hxs
                have hi_lt : xs.length < n := by
                  have := congrArg List.length hxs; simp at this; omega
                obtain ⟨hszAcc, hprev⟩ := hinv
                obtain ⟨hsz1, hsub1, hok1⟩ := encodeBytesF_ok L fuel e es[i]! acc (off + i * ei.size) hstep
                refine ⟨hsub1, hsz1.trans hszAcc, fun V m0 mf hc vs hvs dB sB hdSz hsSz hbytes hnp => ?_⟩
                have hvsSz : vs.size = n := by have := SVsOK.length hvs; simp at this; omega
                obtain ⟨dB1, sB1, hf1, hd1, hs1, hby1, hnp1, hdn1⟩ :=
                  hprev V m0 mf (hc.mono hsub1) vs hvs dB sB hdSz hsSz hbytes hnp
                have hok_i : SVOK V es[i]! vs[xs.length]! := by
                  subst hi_eq
                  rw [getElem!_pos es xs.length (by omega), getElem!_pos vs xs.length (by omega)]
                  have hge := SVsOK.getElem hvs xs.length (by omega) (by simp; omega)
                  simpa [Array.getElem_toList] using hge
                obtain ⟨dB2, sB2, hw2, hd2, hs2, hby2, hnp2, hdn2⟩ :=
                  hok1 V m0 mf hc vs[xs.length]! hok_i dB1 sB1
                    (hd1.trans hszAcc.symm) (hs1.trans hszAcc.symm)
                    (fun j hj => hby1 j (by omega)) (fun j hj => hnp1 j (by omega))
                refine ⟨dB2, sB2, ?_, hd2.trans hszAcc, hs2.trans hszAcc,
                  fun j hj => hby2 j (by omega), fun j hj => hnp2 j (by omega), fun hde => ?_⟩
                · simp only [List.length_append, List.length_cons, List.length_nil]
                  rw [List.range_succ, List.foldlM_append, hf1]
                  simp only [bind, Except.bind, List.foldlM_cons, List.foldlM_nil]
                  subst hi_eq; rw [hw2]; rfl
                · simp only [List.length_append, List.length_cons, List.length_nil, Nat.succ_mul]
                  obtain ⟨hin1, hout1⟩ := hdn1 hde
                  obtain ⟨hin2, hout2⟩ := hdn2 ei hde hei
                  subst hi_eq
                  refine ⟨fun j hj h1 h2 => ?_, fun j hj hout => ?_⟩
                  · by_cases hlt : j < off + xs.length * ei.size
                    · rw [hout2 j (by omega) (Or.inl hlt)]
                      exact hin1 j hj h1 hlt
                    · exact hin2 j (by omega) (by omega) (by omega)
                  · have hcond2 : j < off + xs.length * ei.size ∨ off + xs.length * ei.size + ei.size ≤ j := by
                      rcases hout with h | h
                      · exact Or.inl (by omega)
                      · exact Or.inr (by omega)
                    have hcond1 : j < off ∨ off + xs.length * ei.size ≤ j := by
                      rcases hout with h | h
                      · exact Or.inl h
                      · exact Or.inr (by omega)
                    rw [hout2 j (by omega) hcond2]
                    exact hout1 j hj hcond1
              )
              (List.range n) [] dst d dst' d' rfl
              ⟨rfl, fun _ _ _ _ _ _ dB sB hdSz hsSz hbytes hnp =>
                ⟨dB, sB, rfl, hdSz, hsSz, hbytes, hnp, fun _ =>
                  ⟨fun _ _ h1 h2 => by simp at h2; omega, fun _ _ _ => rfl⟩⟩⟩
              hvec_body
            obtain ⟨hsub, hsz', hresF⟩ := hfold
            refine ⟨hsz', hsub, fun V m0 mf hc v hv dB sB hdSz hsSz hbytes hnp => ?_⟩
            cases v with
            | vec vs =>
              have hvsSz : vs.size = n := by have := SVsOK.length hv; simp at this; omega
              obtain ⟨dB', sB', hfm, hd', hs', hby', hnp', hdn'⟩ :=
                hresF V m0 mf hc vs hv dB sB hdSz hsSz hbytes hnp
              refine ⟨dB', sB', ?_, hd', hs', hby', hnp', fun ti hdense hinfo => ?_⟩
              · conv => lhs; unfold Layout.writeF
                simp only [hres]
                have hwrite_body : (do
                    if vs.size ≠ n then (.error (.unsupported "store: vector length") : R PUnit)
                    let st := (← L.info e).size
                    vs.size.foldM (init := (dB, sB)) fun i _ ds => L.writeF fuel e vs[i] ds.1 ds.2 (off + i * st)) =
                    .ok (dB', sB') := by
                  simp only [hvsSz, ne_eq, not_true_eq_false, ↓reduceIte, hei, bind, Except.bind]
                  rw [nat_foldM_of_range (g := fun ds i => L.writeF fuel e vs[i]! ds.1 ds.2 (off + i * ei.size))
                    (fun i hi ds => by rw [getElem!_pos vs i (by omega)])]
                  simpa [hvsSz, List.length_range] using hfm
                cases hre : L.resolve e with
                | int w =>
                  cases w with
                  | succ m =>
                    cases m with
                    | zero => exact absurd hre hne1
                    | succ m' => exact hwrite_body
                  | zero => exact hwrite_body
                | _ => exact hwrite_body
              · have hde : isDenseF L fuel e = true := by
                  unfold isDenseF at hdense; rw [hres] at hdense
                  cases hre : L.resolve e with
                  | int w =>
                    cases w with
                    | succ m =>
                      cases m with
                      | zero => exact absurd hre hne1
                      | succ m' => simp only [hre, Bool.and_eq_true] at hdense; exact hdense.2
                    | zero => simp only [hre, Bool.and_eq_true] at hdense; exact hdense.2
                  | _ => simp only [hre, Bool.and_eq_true] at hdense; exact hdense.2
                have htis := info_size_vec L hres hne1 hinfo hei
                have hcomm : n * ei.size = ei.size * n := Nat.mul_comm n ei.size
                obtain ⟨hin, hout⟩ := hdn' hde
                simp only [List.nil_append, List.length_range] at hin hout
                exact ⟨fun j hj h1 h2 => hin j hj h1 (by omega),
                  fun j hj ho => hout j hj (by omega)⟩
            | _ => exact hv.elim
      | _ => exact (DM.throw_ok h).elim
    | arr n e =>
      rw [hres] at h
      cases sv with
      | agg es =>
        dsimp only at h
        cases hlen : (es.length == n) with
        | false =>
          simp only [hlen, Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨_, _, h1, _⟩ := DM.bind_ok h
          exact (DM.throw_ok h1).elim
        | true =>
          simp only [hlen, ↓reduceIte, bind, pure_bind] at h
          have hesLen : es.length = n := beq_iff_eq.mp hlen
          cases hei : L.info e with
          | error err => rw [hei] at h; exact (DM.throw_ok h).elim
          | ok ei =>
            rw [hei] at h; dsimp only at h
            have hfold := DM.foldlM_ok (List.range n)
              (fun xs acc dd => acc.size = dst.size ∧
                ∀ (V : Nat → PBV) (m0 mf : Group.Loc → UInt8), dd.Cons V m0 mf →
                ∀ (vs : Array Val), SVsOK V es vs.toList →
                ∀ (dB sB : ByteArray), dB.size = dst.size → sB.size = dst.size →
                  (∀ i < dst.size, (dB.get! i).toNat = (dst[i]!.val V 8).toNat) →
                  (∀ i < dst.size, sB.get! i ≠ stPoison) →
                  ∃ dB' sB',
                    (List.range xs.length).foldlM
                      (fun ds i => L.writeF fuel e vs[i]! ds.1 ds.2 (off + i * ei.alloc))
                      (dB, sB) = .ok (dB', sB') ∧
                    dB'.size = dst.size ∧ sB'.size = dst.size ∧
                    (∀ i < dst.size, (dB'.get! i).toNat = (acc[i]!.val V 8).toNat) ∧
                    (∀ i < dst.size, sB'.get! i ≠ stPoison) ∧
                    (ei.size = ei.alloc → isDenseF L fuel e = true →
                      (∀ j < dst.size, off ≤ j → j < off + xs.length * ei.alloc → sB'.get! j = stInit) ∧
                      (∀ j < dst.size, (j < off ∨ off + xs.length * ei.alloc ≤ j) → sB'.get! j = sB.get! j)))
              (fun xs i rest acc dd acc1 dd1 hxs hinv hstep => by
                have hi_eq := range_elem hxs
                have hi_lt : xs.length < n := by
                  have := congrArg List.length hxs; simp at this; omega
                obtain ⟨hszAcc, hprev⟩ := hinv
                obtain ⟨hsz1, hsub1, hok1⟩ := encodeBytesF_ok L fuel e es[i]! acc (off + i * ei.alloc) hstep
                refine ⟨hsub1, hsz1.trans hszAcc, fun V m0 mf hc vs hvs dB sB hdSz hsSz hbytes hnp => ?_⟩
                have hvsSz : vs.size = n := by have := SVsOK.length hvs; simp at this; omega
                obtain ⟨dB1, sB1, hf1, hd1, hs1, hby1, hnp1, hdn1⟩ :=
                  hprev V m0 mf (hc.mono hsub1) vs hvs dB sB hdSz hsSz hbytes hnp
                have hok_i : SVOK V es[i]! vs[xs.length]! := by
                  subst hi_eq
                  rw [getElem!_pos es xs.length (by omega), getElem!_pos vs xs.length (by omega)]
                  have hge := SVsOK.getElem hvs xs.length (by omega) (by simp; omega)
                  simpa [Array.getElem_toList] using hge
                obtain ⟨dB2, sB2, hw2, hd2, hs2, hby2, hnp2, hdn2⟩ :=
                  hok1 V m0 mf hc vs[xs.length]! hok_i dB1 sB1
                    (hd1.trans hszAcc.symm) (hs1.trans hszAcc.symm)
                    (fun j hj => hby1 j (by omega)) (fun j hj => hnp1 j (by omega))
                refine ⟨dB2, sB2, ?_, hd2.trans hszAcc, hs2.trans hszAcc,
                  fun j hj => hby2 j (by omega), fun j hj => hnp2 j (by omega), fun heqA hde => ?_⟩
                · simp only [List.length_append, List.length_cons, List.length_nil]
                  rw [List.range_succ, List.foldlM_append, hf1]
                  simp only [bind, Except.bind, List.foldlM_cons, List.foldlM_nil]
                  subst hi_eq; rw [hw2]; rfl
                · simp only [List.length_append, List.length_cons, List.length_nil, Nat.succ_mul]
                  obtain ⟨hin1, hout1⟩ := hdn1 heqA hde
                  obtain ⟨hin2, hout2⟩ := hdn2 ei hde hei
                  subst hi_eq
                  refine ⟨fun j hj h1 h2 => ?_, fun j hj hout => ?_⟩
                  · by_cases hlt : j < off + xs.length * ei.alloc
                    · rw [hout2 j (by omega) (Or.inl hlt)]
                      exact hin1 j hj h1 hlt
                    · exact hin2 j (by omega) (by omega) (by omega)
                  · have hcond2 : j < off + xs.length * ei.alloc ∨ off + xs.length * ei.alloc + ei.size ≤ j := by
                      rcases hout with h | h
                      · exact Or.inl (by omega)
                      · exact Or.inr (by omega)
                    have hcond1 : j < off ∨ off + xs.length * ei.alloc ≤ j := by
                      rcases hout with h | h
                      · exact Or.inl h
                      · exact Or.inr (by omega)
                    rw [hout2 j (by omega) hcond2]
                    exact hout1 j hj hcond1
              )
              (List.range n) [] dst d dst' d' rfl
              ⟨rfl, fun _ _ _ _ _ _ dB sB hdSz hsSz hbytes hnp =>
                ⟨dB, sB, rfl, hdSz, hsSz, hbytes, hnp, fun _ _ =>
                  ⟨fun _ _ h1 h2 => by simp at h2; omega, fun _ _ _ => rfl⟩⟩⟩
              h
            obtain ⟨hsub, hsz', hresF⟩ := hfold
            refine ⟨hsz', hsub, fun V m0 mf hc v hv dB sB hdSz hsSz hbytes hnp => ?_⟩
            cases v with
            | agg vs =>
              have hvsSz : vs.size = n := by have := SVsOK.length hv; simp at this; omega
              obtain ⟨dB', sB', hfm, hd', hs', hby', hnp', hdn'⟩ :=
                hresF V m0 mf hc vs hv dB sB hdSz hsSz hbytes hnp
              refine ⟨dB', sB', ?_, hd', hs', hby', hnp', fun ti hdense hinfo => ?_⟩
              · conv => lhs; unfold Layout.writeF
                simp only [hres, hvsSz, ne_eq, not_true_eq_false, ↓reduceIte, hei, bind, Except.bind]
                rw [nat_foldM_of_range (g := fun ds i => L.writeF fuel e vs[i]! ds.1 ds.2 (off + i * ei.alloc))
                  (fun i hi ds => by rw [getElem!_pos vs i (by omega)])]
                simpa [hvsSz, List.length_range] using hfm
              · unfold isDenseF at hdense; simp only [hres, hei, Bool.and_eq_true, beq_iff_eq] at hdense
                have htis := info_size_arr L hres hinfo hei
                have hcomm : n * ei.alloc = ei.alloc * n := Nat.mul_comm n ei.alloc
                obtain ⟨hin, hout⟩ := hdn' hdense.1.2 hdense.2
                simp only [List.nil_append, List.length_range] at hin hout
                exact ⟨fun j hj h1 h2 => hin j hj h1 (by omega),
                  fun j hj ho => hout j hj (by omega)⟩
            | _ => exact hv.elim
      | _ => exact (DM.throw_ok h).elim
    | struct fs packed =>
      rw [hres] at h
      cases sv with
      | agg es =>
        dsimp only at h
        cases hlen : (es.length == fs.length) with
        | false =>
          simp only [hlen, Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨_, _, h1, _⟩ := DM.bind_ok h
          exact (DM.throw_ok h1).elim
        | true =>
          simp only [hlen, ↓reduceIte, bind, pure_bind] at h
          have hesLen : es.length = fs.length := beq_iff_eq.mp hlen
          cases hoffs : L.fieldOffsets fs packed with
          | error err => rw [hoffs] at h; exact (DM.throw_ok h).elim
          | ok offs =>
            rw [hoffs] at h; dsimp only at h
            have hfold : ∀ (l : List (Ty × Nat × SV)) (acc : Array Arg) (dd : Dag) (r : Array Arg) (dd' : Dag),
                (l.foldlM (fun acc (f, fo, ev) => encodeBytesF L fuel f ev acc (off + fo)) acc).run dd = .ok (r, dd') →
                r.size = acc.size ∧ dd.Sub dd' ∧
                ∀ (V : Nat → PBV) (m0 mf : Group.Loc → UInt8), dd'.Cons V m0 mf →
                ∀ (vs : List Val), SVsOK V (l.map fun x => x.2.2) vs →
                ∀ (dB sB : ByteArray), dB.size = acc.size → sB.size = acc.size →
                  (∀ i < acc.size, (dB.get! i).toNat = (acc[i]!.val V 8).toNat) →
                  (∀ i < acc.size, sB.get! i ≠ stPoison) →
                  ∃ dB' sB',
                    ((l.map fun x => x.1).zip ((l.map fun x => x.2.1).zip vs)).foldlM
                      (fun ds (f, fo, e) => L.writeF fuel f e ds.1 ds.2 (off + fo)) (dB, sB) = .ok (dB', sB') ∧
                    dB'.size = acc.size ∧ sB'.size = acc.size ∧
                    (∀ i < acc.size, (dB'.get! i).toNat = (r[i]!.val V 8).toNat) ∧
                    (∀ i < acc.size, sB'.get! i ≠ stPoison) ∧
                    ∀ (cur : Nat) (ti : Info),
                      isDenseF.go L fuel ti cur (l.map fun x => (x.1, x.2.1)) = true →
                      (∀ j < acc.size, off ≤ j → j < off + cur → sB.get! j = stInit) →
                      (∀ j < acc.size, off ≤ j → j < off + ti.size → sB'.get! j = stInit) ∧
                      (∀ j < acc.size, (j < off + cur ∨ off + ti.size ≤ j) → sB'.get! j = sB.get! j) := by
              intro l; induction l with
              | nil =>
                intro acc dd r dd' hm
                simp only [List.foldlM_nil] at hm
                obtain ⟨rfl, rfl⟩ := DM.pure_ok hm
                refine ⟨rfl, Dag.Sub.refl _, fun V m0 mf _ vs hvs dB sB hdSz hsSz hbytes hnp => ?_⟩
                cases vs with
                | nil =>
                  refine ⟨dB, sB, rfl, hdSz, hsSz, hbytes, hnp, fun cur ti hgo hcur => ?_⟩
                  simp only [List.map_nil, isDenseF.go, beq_iff_eq] at hgo
                  rw [← hgo]
                  exact ⟨hcur, fun _ _ _ => rfl⟩
                | cons _ _ => exact hvs.elim
              | cons p l ihl =>
                intro acc dd r dd' hm
                rcases p with ⟨f, fo, ev⟩
                simp only [List.foldlM_cons] at hm
                obtain ⟨acc1, d1, h1, h2⟩ := DM.bind_ok hm
                obtain ⟨hsz1, hsub1, hok1⟩ := encodeBytesF_ok L fuel f ev acc (off + fo) h1
                obtain ⟨hsz2, hsub2, hok2⟩ := ihl acc1 d1 r dd' h2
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
                    fun j hj => hby2 j (by omega), fun j hj => hnp2 j (by omega), fun cur ti hgo hcur => ?_⟩
                  · simp only [List.map_cons, List.zip_cons_cons, List.foldlM_cons, hw1, bind, Except.bind]
                    exact hw2
                  · simp only [List.map_cons, isDenseF.go] at hgo
                    cases hfi : L.info f with
                    | error err => rw [hfi] at hgo; cases hgo
                    | ok fi =>
                      rw [hfi] at hgo; dsimp only at hgo
                      simp only [Bool.and_eq_true, beq_iff_eq] at hgo
                      obtain ⟨⟨hfo, hdf⟩, hgo'⟩ := hgo
                      obtain ⟨hin1, hout1⟩ := hdn1 fi hdf hfi
                      rw [hfo] at hin1 hout1
                      have hcur1 : ∀ j < acc1.size, off ≤ j → j < off + (cur + fi.size) → sB1.get! j = stInit := by
                        intro j hj h1 h2
                        by_cases hlt : j < off + cur
                        · rw [hout1 j (by omega) (Or.inl hlt)]
                          exact hcur j (by omega) h1 hlt
                        · exact hin1 j (by omega) (by omega) (by omega)
                      obtain ⟨hin2, hout2⟩ := hdn2 (cur + fi.size) ti hgo' hcur1
                      refine ⟨fun j hj h1 h2 => hin2 j (by omega) h1 h2, fun j hj hout => ?_⟩
                      have hleEnd : cur + fi.size ≤ ti.size := by
                        have hgo_le : ∀ (lst : List (Ty × Nat)) (c : Nat),
                            isDenseF.go L fuel ti c lst = true → c ≤ ti.size := by
                          intro lst; induction lst with
                          | nil =>
                            intro c hg
                            unfold isDenseF.go at hg
                            simp only [beq_iff_eq] at hg
                            omega
                          | cons q lst ihq =>
                            intro c hg
                            rcases q with ⟨qf, qfo⟩
                            unfold isDenseF.go at hg
                            cases hq : L.info qf with
                            | error _ => rw [hq] at hg; cases hg
                            | ok qi =>
                              rw [hq] at hg; dsimp only at hg
                              simp only [Bool.and_eq_true] at hg
                              have := ihq (c + qi.size) hg.2; omega
                        exact hgo_le _ _ hgo'
                      rcases hout with hlt | hge
                      · rw [hout2 j (by omega) (Or.inl (by omega)), hout1 j hj (Or.inl hlt)]
                      · rw [hout2 j (by omega) (Or.inr hge), hout1 j hj (Or.inr (by omega))]
            obtain ⟨hsz', hsub, hresF⟩ := hfold (fs.zip (offs.zip es)) dst d dst' d' h
            refine ⟨hsz', hsub, fun V m0 mf hc v hv dB sB hdSz hsSz hbytes hnp => ?_⟩
            cases v with
            | agg vs =>
              have hvsSz : vs.size = fs.length := by have := SVsOK.length hv; simp at this; omega
              have hoffs_len : offs.length = fs.length := by
                unfold Layout.fieldOffsets at hoffs
                cases hm : fs.mapM L.info with
                | error _ => rw [hm] at hoffs; cases hoffs
                | ok is =>
                  rw [hm] at hoffs; simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hoffs
                  subst hoffs
                  have hml : ∀ (fs' : List Ty) (is' : List Info),
                      fs'.mapM L.info = .ok is' → is'.length = fs'.length := by
                    intro fs'
                    induction fs' with
                    | nil => intro is' hm'; simp [List.mapM_nil, pure, Except.pure] at hm'; subst hm'; rfl
                    | cons a fs' ih =>
                      intro is' hm'
                      simp only [List.mapM_cons, bind, Except.bind] at hm'
                      cases ha : L.info a with
                      | error _ => rw [ha] at hm'; cases hm'
                      | ok ia =>
                        rw [ha] at hm'
                        cases hl : fs'.mapM L.info with
                        | error _ => rw [hl] at hm'; cases hm'
                        | ok il => rw [hl] at hm'; cases hm'; simp [ih il hl]
                  have := (structGo_spec packed is 0 1).2.2.1
                  simpa [structLayout, hml fs is hm] using this
              have hmap_es : ((fs.zip (offs.zip es)).map fun x => x.2.2) = es := by
                have hgen : ∀ (l1 : List Ty) (l2 : List Nat) (l3 : List SV),
                    l1.length = l3.length → l2.length = l3.length →
                    ((l1.zip (l2.zip l3)).map fun x => x.2.2) = l3 := by
                  intro l1; induction l1 with
                  | nil => intro l2 l3 h1 _; cases l3 with | nil => rfl | cons => simp at h1
                  | cons a l1 ih =>
                    intro l2 l3 h1 h2
                    cases l2 with | nil => simp at h1 h2; omega | cons b l2 =>
                    cases l3 with | nil => simp at h1 | cons c l3 =>
                      simp [ih l2 l3 (by simpa using h1) (by simpa using h2)]
                exact hgen fs offs es hesLen.symm (by omega)
              have hmap_fo : ((fs.zip (offs.zip es)).map fun x => (x.1, x.2.1)) = fs.zip offs := by
                have hgen : ∀ (l1 : List Ty) (l2 : List Nat) (l3 : List SV),
                    l1.length = l3.length → l2.length = l3.length →
                    ((l1.zip (l2.zip l3)).map fun x => (x.1, x.2.1)) = l1.zip l2 := by
                  intro l1; induction l1 with
                  | nil => intro l2 l3 h1 _; cases l2 <;> rfl
                  | cons a l1 ih =>
                    intro l2 l3 h1 h2
                    cases l2 with | nil => simp at h1 h2; omega | cons b l2 =>
                    cases l3 with | nil => simp at h1 | cons c l3 =>
                      simp [ih l2 l3 (by simpa using h1) (by simpa using h2)]
                exact hgen fs offs es hesLen.symm (by omega)
              have hmap_f : ((fs.zip (offs.zip es)).map fun x => x.1) = fs := by
                have := congrArg (List.map Prod.fst) hmap_fo
                simpa [List.map_map, Function.comp_def, List.map_fst_zip (by omega : fs.length ≤ offs.length)] using this
              have hmap_o : ((fs.zip (offs.zip es)).map fun x => x.2.1) = offs := by
                have := congrArg (List.map Prod.snd) hmap_fo
                simpa [List.map_map, Function.comp_def, List.map_snd_zip (by omega : offs.length ≤ fs.length)] using this
              have hv' : SVsOK V ((fs.zip (offs.zip es)).map fun x => x.2.2) vs.toList := by
                rwa [hmap_es]
              obtain ⟨dB', sB', hfm, hd', hs', hby', hnp', hdn'⟩ :=
                hresF V m0 mf hc vs.toList hv' dB sB hdSz hsSz hbytes hnp
              rw [hmap_f, hmap_o] at hfm
              refine ⟨dB', sB', ?_, hd', hs', hby', hnp', fun ti hdense hinfo => ?_⟩
              · conv => lhs; unfold Layout.writeF
                simp only [hres, hvsSz, ne_eq, not_true_eq_false, ↓reduceIte, hoffs, bind, Except.bind]
                exact hfm
              · unfold isDenseF at hdense
                simp only [hres, hinfo, hoffs, Bool.and_eq_true] at hdense
                have hgo := hdense.2
                rw [← hmap_fo] at hgo
                obtain ⟨hin, hout⟩ := hdn' 0 ti hgo (fun _ _ h1 h2 => by omega)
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
        getElem!_pos _ i (by simp; exact hi)]
      simp [zeros])
    (fun i hi => by
      simp only [Array.size_replicate] at hi
      rw [get!_eq_data, getElem!_pos _ i (by simp; exact hi)]
      simp; decide)
  simp only [Array.size_replicate] at hdSz hsSz hbytes hnp hdn
  refine ⟨dB, sB, hw, hdSz, hsSz, hbytes, hnp, fun ti hdense hinfo htis j hj => ?_⟩
  exact (hdn ti hdense hinfo).1 j hj (Nat.zero_le _) (by omega)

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
  refine ⟨dB, ?_, hdSz, by omega, fun i hi => by
    have := hbytes i hi
    simpa [ByteArray.get!] using this⟩
  simp only [Concrete.codec] at hn ⊢
  rw [← hn]
  simp only [henc, bind, Except.bind, hpo, Bool.false_eq_true, ↓reduceIte]; rfl

end AIRLean.Prove
