import AIRLean.Taint.TaintNIFull
import AIRLean.Sem.MonitorSound
import AIRLean.Sem.Concrete
import AIRLean.IR.CFG

/-!
# The concrete evaluator as a `TaintNIFull.Sem` model

Instantiates `TaintNIFull.Sem` directly from `Sem.Eval` and `Sem.Concrete.ops` (`evalSem`),
proves its model obligations (`evalSem_ok`, `evalDeps`), connects `IR.CFG.regions` (`regions_ok`)
and a decidable root-table checker (`rootsOKB`, `rootsOKB_iff`), proves a concrete simulation
from `Eval.step` / `Eval.run` into `TaintNIFull.step` / `TaintNIFull.Reach` (`eval_step_sim`,
`eval_run_reach`), and instantiates `MonitorSound.ni_bits` end-to-end (`eval_ni_bits`,
`eval_ni_concrete`).

**Model fidelity.**
* `evalSem` wraps `Eval`'s expression evaluators (`ibinLane`, `icmpLane`, `fbinLane`, `fcmpLane`,
  `castVal`, `freezeVal`, `selectVal`, `shuffleVal`, `extractVal`, `insertVal`, `Concrete.gep`,
  `Concrete.bitcast`, `Concrete.pcast`, `Concrete.pcmp`, pure `Concrete.call`) and returns
  `.ok none` (oracle-supplied) whenever an instruction is approximate (`approx = true`),
  `freeze` observes poison or undef, or a non-provenance-preserving operand has undef.
* Scalar integer division by zero (`isDiv op` with divisor `.int w 0`, `okW w`) faults
  `.divByZero` independent of the dividend, matching LLVM 14 LangRef, `Int.V.binop` and
  `Rules.divTier`, so `evalDeps` needs only operand `[1]` for `divByZero` and `[0, 1]` for
  `divOverflow`. (`Eval.ibinLane` returns poison on `poison / 0`, so `eval_step_sim` records the
  exact `DivTyped` side condition on scalar division by zero.)
* Memory bytes are `(data, state) : UInt8 × UInt8` pairs matching `Sem.Mem`; `enc` and `dec` go
  through `Layout.encode` and `Layout.decode` with guaranteed length `n`, and typed loads and
  stores lower via a fresh scratch register (`load` + `decode`, `encode` + `store`) so every
  scalar, vector, array and struct layout is exact byte-for-byte.
-/

namespace AIRLean.Sem.EvalModel
open AIRLean.IR AIRLean.Sem AIRLean.Sem.Eval AIRLean.Sem.Shadow

/-! ## Byte encoding and decoding through `Layout` -/

/-- Recover a scalar storage type from a value. -/
def scalarTyOf : Val → Option Ty
  | .int w _ => some (.int w)
  | .flt k _ => some (.float k)
  | .ptr as _ => some (.ptr (.int 8) as)
  | .poison t => some t
  | .undef t => some t
  | _ => none

/-- Recover a storage type from a value when encoding directly. -/
def valTyOf : Val → Option Ty
  | .vec es => match es[0]? with
    | some e => (scalarTyOf e).map (.vec es.size)
    | none => none
  | v => scalarTyOf v

/-- Encode one byte-leaf value using `Layout.encode`. -/
def encByteLeaf (L : Layout) (v : Val) : UInt8 × UInt8 :=
  match L.encode (.int 8) v 1 with
  | .ok (d, s) => (d.get! 0, s.get! 0)
  | .error _ => (0, stUndef)

/-- Encode `v` as `n` `(data, state)` byte pairs through `Layout.encode`.
An `n`-element byte-leaf aggregate encodes element-by-element via `Layout.encode (.int 8)`;
other values encode through `Layout.encode` directly. Length is always `n`. -/
def encBytes (L : Layout) (n : Nat) (v : Val) : List (UInt8 × UInt8) :=
  match v with
  | .agg es =>
    if es.size == n then (List.range n).map fun i => encByteLeaf L (es.getD i (.undef (.int 8)))
    else List.replicate n (0, stUndef)
  | _ =>
    match valTyOf v with
    | some t =>
      match L.encode t v n with
      | .ok (d, s) => (List.range n).map fun i => (d.get! i, s.get! i)
      | .error _ => List.replicate n (0, stUndef)
    | none => List.replicate n (0, stUndef)

/-- Decode `n` `(data, state)` byte pairs through `Layout.decode (.int 8)` into an `n`-element
byte-leaf aggregate (lossless for `Layout.decode` at any type). -/
def decBytes (L : Layout) (n : Nat) (bs : List (UInt8 × UInt8)) : Val :=
  let d : ByteArray := ⟨(bs.map Prod.fst).toArray⟩
  let s : ByteArray := ⟨(bs.map Prod.snd).toArray⟩
  .agg ((Array.range n).map fun i => (L.decode (.int 8) d s i).toOption.getD (.undef (.int 8)))

/-- Unpack an `n`-element byte-leaf aggregate back into `(data, state)` `ByteArray`s. -/
def unpackBytes (L : Layout) (n : Nat) (v : Val) : Option (ByteArray × ByteArray) :=
  match v with
  | .agg es =>
    if es.size == n then
      let ps := (Array.range n).map fun i => encByteLeaf L (es.getD i (.undef (.int 8)))
      some (⟨ps.map Prod.fst⟩, ⟨ps.map Prod.snd⟩)
    else none
  | _ => none

theorem encBytes_length (L : Layout) (n : Nat) (v : Val) : (encBytes L n v).length = n := by
  unfold encBytes
  split
  · split <;> simp
  · split
    · split <;> simp
    · simp

private theorem u8_toUInt64_and_mask8 (b : UInt8) : b.toUInt64 &&& mask 8 = b.toUInt64 := by
  apply UInt64.toNat_inj.mp
  rw [toNat_and_mask _ 8 (by decide), UInt8.toNat_toUInt64]
  exact Nat.mod_eq_of_lt b.toNat_lt

private theorem decode_int8 (L : Layout) (d s : ByteArray) (i : Nat) :
    L.decode (.int 8) d s i =
      if s.get! i == stPoison then .ok (.poison (.int 8))
      else if s.get! i == stUndef then .ok (.undef (.int 8))
      else .ok (.int 8 (d.get! i).toUInt64) := by
  rw [decode_leaf L (.int 8) d s i (.inl ⟨8, rfl⟩)]
  simp only [leafSize, anyEq, Bool.or_false, readLeaf, show (8 : Nat) ≤ 64 by decide, ite_true,
    getLE, UInt64.zero_mul, UInt64.add_zero, u8_toUInt64_and_mask8, pure, Except.pure]

private theorem encByteLeaf_poison (L : Layout) :
    encByteLeaf L (.poison (.int 8)) = (0, stPoison) := by
  simp [encByteLeaf, Layout.encode, layoutFuel, Layout.writeF, Layout.info, Layout.infoF,
    bind, Except.bind, pure, Except.pure, fill, zeros, ByteArray.set!, ByteArray.get!]

private theorem encByteLeaf_undef (L : Layout) :
    encByteLeaf L (.undef (.int 8)) = (0, stUndef) := by
  simp [encByteLeaf, Layout.encode, layoutFuel, Layout.writeF, Layout.info, Layout.infoF,
    bind, Except.bind, pure, Except.pure, fill, zeros, ByteArray.set!, ByteArray.get!]

private theorem encByteLeaf_int8 (L : Layout) (b : UInt8) :
    encByteLeaf L (.int 8 b.toUInt64) = (b, stInit) := by
  have hb : b.toUInt64.toUInt8 = b := by
    apply UInt8.toNat_inj.mp
    rw [UInt64.toNat_toUInt8, UInt8.toNat_toUInt64, Nat.mod_eq_of_lt b.toNat_lt]
  simp [encByteLeaf, Layout.encode, layoutFuel, Layout.writeF, Layout.resolve, leafBits,
    u8_toUInt64_and_mask8, bind, Except.bind, pure, Except.pure, putLE, fill, zeros,
    ByteArray.set!, ByteArray.get!, hb]

/-- Invariant on `(data, state)` pairs produced by `Layout.encode`: fixed length `n`, state bytes
are in `{stInit, stUndef, stPoison}`, and non-initialised bytes carry data `0`. -/
def EncodeInv (n : Nat) (d s : ByteArray) : Prop :=
  d.size = n ∧ s.size = n ∧
  ∀ j < n, (s.get! j = stInit ∨ s.get! j = stUndef ∨ s.get! j = stPoison) ∧
    (s.get! j ≠ stInit → d.get! j = 0)

private theorem encodeInv_fill_zero {n : Nat} {d s : ByteArray} (h : EncodeInv n d s)
    (o m : Nat) (st : UInt8) (hst : st = stInit ∨ st = stUndef ∨ st = stPoison) :
    EncodeInv n (fill d o 0 m) (fill s o st m) := by
  obtain ⟨hd, hs, hi⟩ := h
  refine ⟨by rw [size_fill, hd], by rw [size_fill, hs], fun j hj => ?_⟩
  rw [get!_fill, get!_fill, hd, hs]
  split
  · exact ⟨hst, fun _ => rfl⟩
  · exact hi j hj

private theorem encodeInv_putLE_init {n : Nat} {d s : ByteArray} (h : EncodeInv n d s)
    (o : Nat) (x : UInt64) (m : Nat) :
    EncodeInv n (putLE d o x m) (fill s o stInit m) := by
  obtain ⟨hd, hs, hi⟩ := h
  refine ⟨by rw [size_putLE, hd], by rw [size_fill, hs], fun j hj => ?_⟩
  rw [get!_fill, hs]
  by_cases hc : o ≤ j ∧ j < o + m ∧ j < n
  · rw [ite_eq_left hc]; exact ⟨.inl rfl, fun hn => absurd rfl hn⟩
  · rw [ite_eq_right hc]
    have hout : j < o ∨ o + m ≤ j := by omega
    rw [get!_putLE_out _ _ _ _ _ hout]
    exact hi j hj

private theorem foldM_nat_inv {α : Type} (P : α → Prop)
    (k : Nat) (f : (i : Nat) → i < k → α → R α) (init res : α)
    (hi : P init)
    (hf : ∀ i (hi : i < k) a b, P a → f i hi a = .ok b → P b)
    (h : Nat.foldM (m := R) k f init = .ok res) : P res := by
  have helper : ∀ (F : ∀ i, i ≤ k → α → R α),
      (∀ h a, F 0 h a = .ok a) →
      (∀ i h a, F (i + 1) h a = (f (k - i - 1) (by omega) a >>= F i (Nat.le_of_succ_le h))) →
      ∀ (j : Nat) (hj : j ≤ k) (a : α), P a → F j hj a = .ok res → P res := by
    intro F h0 hs j
    induction j with
    | zero =>
      intro _ a ha h'
      rw [h0] at h'
      exact (Except.ok.inj h') ▸ ha
    | succ j ih =>
      intro hj a ha h'
      rw [hs] at h'
      simp only [bind, Except.bind] at h'
      cases hfa : f (k - j - 1) (by omega) a with
      | error _ => rw [hfa] at h'; cases h'
      | ok b =>
        rw [hfa] at h'
        exact ih (Nat.le_of_succ_le hj) b (hf _ _ _ _ ha hfa) h'
  unfold Nat.foldM at h
  exact helper _ (fun _ _ => rfl) (fun _ _ _ => rfl) k (Nat.le_refl k) init hi h

private theorem foldlM_list_inv {α β : Type} (P : α → Prop) :
    ∀ (l : List β) (f : α → β → R α) (init res : α),
      P init →
      (∀ a x b, x ∈ l → P a → f a x = .ok b → P b) →
      l.foldlM f init = .ok res → P res
  | [], _, init, res, hi, _, h => by
    simp only [List.foldlM, pure, Except.pure, Except.ok.injEq] at h
    exact h ▸ hi
  | x :: l, f, init, res, hi, hf, h => by
    simp only [List.foldlM, bind, Except.bind] at h
    cases hf' : f init x with
    | error e => rw [hf'] at h; cases h
    | ok acc =>
      rw [hf'] at h
      exact foldlM_list_inv P l f acc res (hf init x acc (by simp) hi hf')
        (fun a y b hy => hf a y b (List.mem_cons_of_mem _ hy)) h

private theorem packVecI1Byte_st (es : Array Val) (b : Nat) {byte st : UInt8}
    (h : packVecI1Byte es b = .ok (byte, st)) :
    st = stInit ∨ st = stUndef ∨ st = stPoison := by
  unfold packVecI1Byte at h
  split at h
  · cases h
  exact foldM_nat_inv (fun p : UInt8 × UInt8 => p.2 = stInit ∨ p.2 = stUndef ∨ p.2 = stPoison)
    8 _ (0, stInit) (byte, st) (.inl rfl)
    (fun k _ a r ha hf => by
      by_cases hlt : b * 8 + k < es.size
      · simp only [hlt, dite_true] at hf
        cases hv : es[b * 8 + k] with
        | int w v =>
          rw [hv] at hf
          by_cases hw : w = 1
          · subst hw; simp only [pure, Except.pure, Except.ok.injEq] at hf; subst hf; exact ha
          · cases w with
            | zero => simp at hf
            | succ w' => cases w' with
              | zero => exact absurd rfl hw
              | succ _ => simp at hf
        | poison _ =>
          rw [hv] at hf; simp only [pure, Except.pure, Except.ok.injEq] at hf; subst hf; exact .inr (.inr rfl)
        | undef _ =>
          rw [hv] at hf; simp only [pure, Except.pure, Except.ok.injEq] at hf; subst hf
          by_cases hp : (a.2 == stPoison) = true
          · simp [hp]
          · simp [hp]
        | _ => rw [hv] at hf; simp at hf
      · simp only [hlt, dite_false, pure, Except.pure, Except.ok.injEq] at hf; subst hf; exact ha) h

private theorem encodeInv_set_byte {n : Nat} {d s : ByteArray} (h : EncodeInv n d s)
    (pos : Nat) (byte st : UInt8) (hst : st = stInit ∨ st = stUndef ∨ st = stPoison) :
    EncodeInv n (d.set! pos (if st == stInit then byte else 0)) (s.set! pos st) := by
  obtain ⟨hd, hs, hi⟩ := h
  refine ⟨by rw [size_set!, hd], by rw [size_set!, hs], fun j hj => ?_⟩
  rw [get!_set!, get!_set!, hd, hs]
  by_cases hp : pos = j
  · subst hp
    simp only [hj]
    refine ⟨hst, fun hne => ?_⟩
    have hbeq : (st == stInit) = false := beq_false_of_ne hne
    simp [hbeq]
  · simp only [hp, false_and, ite_false]
    exact hi j hj

private theorem encodeInv_putLE2_init {n : Nat} {d s : ByteArray} (h : EncodeInv n d s)
    (o : Nat) (lo hi_bits : UInt64) (m : Nat) (hm : 8 ≤ m) :
    EncodeInv n (putLE (putLE d o lo 8) (o + 8) hi_bits (m - 8)) (fill s o stInit m) := by
  obtain ⟨hd, hs, hi⟩ := h
  refine ⟨by rw [size_putLE, size_putLE, hd], by rw [size_fill, hs], fun j hj => ?_⟩
  rw [get!_fill, hs]
  by_cases hc : o ≤ j ∧ j < o + m ∧ j < n
  · rw [ite_eq_left hc]; exact ⟨.inl rfl, fun hn => absurd rfl hn⟩
  · rw [ite_eq_right hc]
    have hout : j < o ∨ o + m ≤ j := by omega
    rw [get!_putLE_out _ _ _ _ _ (by omega), get!_putLE_out _ _ _ _ _ (by omega)]
    exact hi j hj

private theorem writeF_inv (L : Layout) (n : Nat) :
    ∀ (fuel : Nat) (t : Ty) (v : Val) (d s : ByteArray) (o : Nat) (d' s' : ByteArray),
      EncodeInv n d s → L.writeF fuel t v d s o = .ok (d', s') → EncodeInv n d' s'
  | 0, _, _, _, _, _, _, _, _, h => by simp [Layout.writeF] at h
  | fuel + 1, t, v, d, s, o, d', s', hi, h => by
    unfold Layout.writeF at h
    split at h
    · cases hinfo : L.info t with
      | error _ => simp [hinfo, bind, Except.bind] at h
      | ok info =>
        simp only [hinfo, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact encodeInv_fill_zero hi o info.size stUndef (.inr (.inl rfl))
    · cases hinfo : L.info t with
      | error _ => simp [hinfo, bind, Except.bind] at h
      | ok info =>
        simp only [hinfo, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact encodeInv_fill_zero hi o info.size stPoison (.inr (.inr rfl))
    · split at h
      · next w _ =>
        match v with
        | .wide w' lo hi_bits =>
          dsimp only at h
          by_cases hw : w = w' ∧ 64 < w ∧ w ≤ 128
          · rw [ite_eq_left hw] at h
            simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact encodeInv_putLE2_init hi o lo (hi_bits &&& mask (w - 64)) ((w + 7) / 8) (by omega)
          · rw [ite_eq_right hw] at h; cases h
        | .int w' b =>
          dsimp only at h
          cases hlb : leafBits (.int w) (.int w' b) with
          | error _ => simp [hlb, bind, Except.bind] at h
          | ok x =>
            simp only [hlb, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact encodeInv_putLE_init hi o x ((w + 7) / 8)
        | .flt _ _ | .ptr _ _ | .poison _ | .undef _ | .vec _ | .agg _ =>
          simp [leafBits, bind, Except.bind] at h
      · next k _ =>
        cases hlb : leafBits (.float k) v with
        | error _ => simp [hlb, bind, Except.bind] at h
        | ok x =>
          simp only [hlb, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact encodeInv_putLE_init hi o x (k.bits / 8)
      · next pt sp _ =>
        cases hlb : leafBits (.ptr pt sp) v with
        | error _ => simp [hlb, bind, Except.bind] at h
        | ok x =>
          simp only [hlb, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact encodeInv_putLE_init hi o x 8
      · next k e _ =>
        cases v with
        | vec es =>
          cases hre : L.resolve e with
          | int w =>
            by_cases hw : w = 1
            · subst hw; simp only [hre] at h
              by_cases hsz : es.size ≠ k
              · simp [hsz, bind, Except.bind] at h
              · simp only [hsz, ite_false] at h
                exact foldM_nat_inv (fun p : ByteArray × ByteArray => EncodeInv n p.1 p.2)
                  _ _ (d, s) (d', s') hi
                  (fun b _ a r ha hf => by
                    simp only [bind, Except.bind] at hf
                    cases hp : packVecI1Byte es b with
                    | error _ => rw [hp] at hf; cases hf
                    | ok p =>
                      rw [hp] at hf
                      simp only [pure, Except.pure, Except.ok.injEq] at hf
                      subst hf
                      exact encodeInv_set_byte ha (o + b) p.1 p.2 (packVecI1Byte_st es b hp)) h
            · simp only [hre] at h
              split at h
              · next heq _ => exact absurd (Ty.int.inj heq) hw
              · split at h
                · cases h
                · simp only [bind, Except.bind] at h
                  cases hinfo : L.info e with
                  | error _ => simp [hinfo] at h
                  | ok info =>
                    simp only [hinfo] at h
                    exact foldM_nat_inv (fun p : ByteArray × ByteArray => EncodeInv n p.1 p.2)
                      _ _ (d, s) (d', s') hi
                      (fun i _ a b ha hstep => writeF_inv L n fuel e _ a.1 a.2 _ b.1 b.2 ha hstep) h
              · cases h
          | _ =>
            rw [hre] at h; dsimp only at h
            split at h
            · cases h
            · simp only [bind, Except.bind] at h
              cases hinfo : L.info e with
              | error _ => simp [hinfo] at h
              | ok info =>
                simp only [hinfo] at h
                exact foldM_nat_inv (fun p : ByteArray × ByteArray => EncodeInv n p.1 p.2)
                  es.size _ (d, s) (d', s') hi
                  (fun i _ a b ha hstep => writeF_inv L n fuel e es[i] a.1 a.2 _ b.1 b.2 ha hstep) h
        | _ =>
          cases hre : L.resolve e with
          | int w => simp [hre] at h
          | _ => simp [hre] at h
      · next k e _ =>
        cases v with
        | agg es =>
          dsimp only at h
          split at h
          · cases h
          · cases hinfo : L.info e with
            | error _ => simp [hinfo, bind, Except.bind] at h
            | ok info =>
              simp only [hinfo, bind, Except.bind] at h
              exact foldM_nat_inv (fun p : ByteArray × ByteArray => EncodeInv n p.1 p.2)
                es.size _ (d, s) (d', s') hi
                (fun i _ a b ha hstep => writeF_inv L n fuel e es[i] a.1 a.2 _ b.1 b.2 ha hstep) h
        | _ => cases h
      · next fs packed _ =>
        cases v with
        | agg es =>
          dsimp only at h
          split at h
          · cases h
          · cases hoff : L.fieldOffsets fs packed with
            | error _ => simp [hoff, bind, Except.bind] at h
            | ok offs =>
              simp only [hoff, bind, Except.bind] at h
              exact foldlM_list_inv (fun p : ByteArray × ByteArray => EncodeInv n p.1 p.2)
                (fs.zip (offs.zip es.toList)) _ (d, s) (d', s') hi
                (fun a x b _ ha hstep => writeF_inv L n fuel x.1 x.2.2 a.1 a.2 _ b.1 b.2 ha hstep) h
        | _ => cases h
      · cases h

theorem encode_inv (L : Layout) (t : Ty) (v : Val) (n : Nat) (d s : ByteArray)
    (h : L.encode t v n = .ok (d, s)) : EncodeInv n d s := by
  refine writeF_inv L n layoutFuel t v (zeros n) ⟨Array.replicate n stUndef⟩ 0 d s ?_ h
  refine ⟨by simp [zeros, ByteArray.size], by simp [ByteArray.size], fun j hj => ?_⟩
  have h1 : (zeros n).get! j = 0 := by
    simp [zeros, ByteArray.get!, hj]
  have h2 : (⟨Array.replicate n stUndef⟩ : ByteArray).get! j = stUndef := by
    simp [ByteArray.get!, hj]
  rw [h1, h2]
  exact ⟨.inr (.inl rfl), fun _ => rfl⟩

private theorem byteArray_get!_of_list {l : List UInt8} {i : Nat} (hi : i < l.length) :
    (⟨l.toArray⟩ : ByteArray).get! i = l[i] := by
  simp [ByteArray.get!, hi]

/-- Round-tripping an `EncodeInv` `(d, s)` through `decBytes` and `encBytes` is the identity. -/
theorem encBytes_decBytes_inv (L : Layout) (n : Nat) (d s : ByteArray) (hi : EncodeInv n d s) :
    let bs := (List.range n).map fun i => (d.get! i, s.get! i)
    encBytes L n (decBytes L n bs) = bs := by
  intro bs
  have hlen : bs.length = n := by simp [bs]
  unfold encBytes decBytes
  simp only [Array.size_map, Array.size_range, beq_self_eq_true, ite_true]
  refine List.ext_getElem (by simp [bs]) fun i h1 h2 => ?_
  have hin : i < n := by simpa using h1
  simp only [List.getElem_map, List.getElem_range, bs]
  have hget : (((Array.range n).map fun i =>
      (L.decode (.int 8) ⟨(bs.map Prod.fst).toArray⟩ ⟨(bs.map Prod.snd).toArray⟩ i).toOption.getD
        (.undef (.int 8))).getD i (.undef (.int 8))) =
      (L.decode (.int 8) ⟨(bs.map Prod.fst).toArray⟩ ⟨(bs.map Prod.snd).toArray⟩ i).toOption.getD
        (.undef (.int 8)) := by
    simp [Array.getD_eq_getD_getElem?, hin]
  rw [hget, decode_int8]
  have hd_eq : (⟨(bs.map Prod.fst).toArray⟩ : ByteArray).get! i = d.get! i := by
    rw [byteArray_get!_of_list (by simp [bs, hin])]; simp [bs]
  have hs_eq : (⟨(bs.map Prod.snd).toArray⟩ : ByteArray).get! i = s.get! i := by
    rw [byteArray_get!_of_list (by simp [bs, hin])]; simp [bs]
  rw [hd_eq, hs_eq]
  obtain ⟨_, _, hinv⟩ := hi
  obtain ⟨hst, hzero⟩ := hinv i hin
  rcases hst with hs | hs | hs
  · rw [hs]
    have h1' : (stInit == stPoison) = false := rfl
    have h2' : (stInit == stUndef) = false := rfl
    simp only [h1', h2', Bool.false_eq_true, ite_false, Except.toOption, Option.getD_some]
    exact encByteLeaf_int8 L (d.get! i)
  · rw [hs]
    have h1' : (stUndef == stPoison) = false := rfl
    have h2' : (stUndef == stUndef) = true := rfl
    simp only [h1', h2', Bool.false_eq_true, ite_false, ite_true, Except.toOption, Option.getD_some]
    rw [encByteLeaf_undef, hzero (by rw [hs]; decide)]
  · rw [hs]
    have h1' : (stPoison == stPoison) = true := rfl
    simp only [h1', ite_true, Except.toOption, Option.getD_some]
    rw [encByteLeaf_poison, hzero (by rw [hs]; decide)]

/-- Unpacking `decBytes L n bs` preserves `stPoison`, `stUndef`, and data of non-poison/non-undef
bytes at every index `i < n`. -/
theorem unpackBytes_decBytes (L : Layout) (n : Nat) (bs : List (UInt8 × UInt8)) (hl : bs.length = n) :
    ∃ d' s', unpackBytes L n (decBytes L n bs) = some (d', s') ∧
      ∀ i (hi : i < n),
        (s'.get! i == stPoison) = ((bs[i]'(hl ▸ hi)).2 == stPoison) ∧
        (s'.get! i == stUndef) = ((bs[i]'(hl ▸ hi)).2 == stUndef) ∧
        ((bs[i]'(hl ▸ hi)).2 ≠ stPoison → (bs[i]'(hl ▸ hi)).2 ≠ stUndef →
          d'.get! i = (bs[i]'(hl ▸ hi)).1) := by
  let d0 : ByteArray := ⟨(bs.map Prod.fst).toArray⟩
  let s0 : ByteArray := ⟨(bs.map Prod.snd).toArray⟩
  let es := (Array.range n).map fun i => (L.decode (.int 8) d0 s0 i).toOption.getD (.undef (.int 8))
  let ps := (Array.range n).map fun i => encByteLeaf L (es.getD i (.undef (.int 8)))
  refine ⟨⟨ps.map Prod.fst⟩, ⟨ps.map Prod.snd⟩, ?_, fun i hi => ?_⟩
  · unfold unpackBytes decBytes
    simp only [Array.size_map, Array.size_range, beq_self_eq_true, ite_true, d0, s0, es, ps]
  · have hpi : ps[i]'(by simp [ps, hi]) = encByteLeaf L (es.getD i (.undef (.int 8))) := by
      simp [ps]
    have hei : es.getD i (.undef (.int 8)) =
        (L.decode (.int 8) d0 s0 i).toOption.getD (.undef (.int 8)) := by
      simp [es, Array.getD_eq_getD_getElem?, hi]
    have hd_get : (⟨ps.map Prod.fst⟩ : ByteArray).get! i = (ps[i]'(by simp [ps, hi])).1 := by
      simp [ByteArray.get!, Array.getD_eq_getD_getElem?, ps, hi]
    have hs_get : (⟨ps.map Prod.snd⟩ : ByteArray).get! i = (ps[i]'(by simp [ps, hi])).2 := by
      simp [ByteArray.get!, Array.getD_eq_getD_getElem?, ps, hi]
    have hd0 : d0.get! i = (bs[i]'(hl ▸ hi)).1 := by
      rw [show d0 = ⟨(bs.map Prod.fst).toArray⟩ from rfl,
        byteArray_get!_of_list (by simp [hl, hi])]; simp
    have hs0 : s0.get! i = (bs[i]'(hl ▸ hi)).2 := by
      rw [show s0 = ⟨(bs.map Prod.snd).toArray⟩ from rfl,
        byteArray_get!_of_list (by simp [hl, hi])]; simp
    rw [hd_get, hs_get, hpi, hei, decode_int8, hd0, hs0]
    by_cases hp : (bs[i]'(hl ▸ hi)).2 = stPoison
    · rw [hp]
      simp only [beq_self_eq_true, ite_true, Except.toOption, Option.getD_some, encByteLeaf_poison]
      exact ⟨by decide, by decide, fun h => absurd rfl h⟩
    · have hpf : ((bs[i]'(hl ▸ hi)).2 == stPoison) = false := beq_false_of_ne hp
      rw [hpf]
      simp only [Bool.false_eq_true, ite_false]
      by_cases hu : (bs[i]'(hl ▸ hi)).2 = stUndef
      · rw [hu]
        simp only [beq_self_eq_true, ite_true, Except.toOption, Option.getD_some, encByteLeaf_undef]
        exact ⟨by decide, by decide, fun _ h => absurd rfl h⟩
      · have huf : ((bs[i]'(hl ▸ hi)).2 == stUndef) = false := beq_false_of_ne hu
        rw [huf]
        simp only [Bool.false_eq_true, ite_false, Except.toOption, Option.getD_some, encByteLeaf_int8]
        exact ⟨by simp [stInit, stPoison], by simp [stInit, stUndef], fun _ _ => trivial⟩

/-- `Layout.readF` at type `t` reads only bytes within `[o, o + n)`. -/
def FitsRead (L : Layout) : Nat → Ty → Nat → Prop
  | 0, _, _ => True
  | fuel + 1, t, n =>
    match L.resolve t with
    | .vec k e =>
      match L.resolve e with
      | .int 1 => (k + 7) / 8 ≤ n
      | _ => ∀ info, L.info e = .ok info → ∀ i < k, i * info.size ≤ n ∧ FitsRead L fuel e (n - i * info.size)
    | .arr k e =>
      ∀ info, L.info e = .ok info → ∀ i < k, i * info.alloc ≤ n ∧ FitsRead L fuel e (n - i * info.alloc)
    | .struct fs packed =>
      ∀ offs, L.fieldOffsets fs packed = .ok offs →
        ∀ p ∈ fs.zip offs, p.2 ≤ n ∧ FitsRead L fuel p.1 (n - p.2)
    | t'@(.int _) | t'@(.float _) | t'@(.ptr _ _) => leafSize t' ≤ n
    | _ => True

private theorem list_mapM_congr {α β : Type} {f g : α → R β} :
    ∀ (l : List α), (∀ x ∈ l, f x = g x) → l.mapM f = l.mapM g
  | [], _ => rfl
  | x :: l, h => by
    simp only [List.mapM_cons, h x (by simp)]
    rw [list_mapM_congr l (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private theorem array_mapM_congr {α β : Type} {f g : α → R β} (xs : Array α)
    (h : ∀ x ∈ xs.toList, f x = g x) : xs.mapM f = xs.mapM g := by
  have hl := list_mapM_congr xs.toList h
  simpa [Array.mapM_eq_mapM_toList] using congrArg (Functor.map List.toArray) hl

private theorem anyEq_congr_iff (s₁ s₂ : ByteArray) (o₁ o₂ : Nat) (c : UInt8) :
    ∀ (m : Nat), (∀ j < m, (s₁.get! (o₁ + j) == c) = (s₂.get! (o₂ + j) == c)) →
      anyEq s₁ o₁ c m = anyEq s₂ o₂ c m
  | 0, _ => rfl
  | m + 1, h => by
    simp only [anyEq]
    have h0 := h 0 (by omega); simp only [Nat.add_zero] at h0
    rw [h0, anyEq_congr_iff s₁ s₂ (o₁ + 1) (o₂ + 1) c m (fun j hj => by
      have := h (j + 1) (by omega)
      rwa [show o₁ + (j + 1) = o₁ + 1 + j by omega, show o₂ + (j + 1) = o₂ + 1 + j by omega] at this)]

private theorem anyEq_false_get (s : ByteArray) (o : Nat) (c : UInt8) :
    ∀ (m : Nat), anyEq s o c m = false → ∀ j < m, s.get! (o + j) ≠ c
  | 0, _, _, hj => by omega
  | m + 1, h, j, hj => by
    simp only [anyEq, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
    cases j with
    | zero => simpa using h.1
    | succ j =>
      have := anyEq_false_get s (o + 1) c m h.2 j (by omega)
      rwa [show o + 1 + j = o + (j + 1) by omega] at this

private theorem readF_congr (L : Layout) (d₁ s₁ d₂ s₂ : ByteArray) :
    ∀ (fuel : Nat) (t : Ty) (o₁ o₂ n : Nat),
      (∀ j < n,
        (s₁.get! (o₁ + j) == stPoison) = (s₂.get! (o₂ + j) == stPoison) ∧
        (s₁.get! (o₁ + j) == stUndef) = (s₂.get! (o₂ + j) == stUndef) ∧
        (s₁.get! (o₁ + j) ≠ stPoison → s₁.get! (o₁ + j) ≠ stUndef →
          d₁.get! (o₁ + j) = d₂.get! (o₂ + j))) →
      FitsRead L fuel t n →
      L.readF fuel t d₁ s₁ o₁ = L.readF fuel t d₂ s₂ o₂
  | 0, _, _, _, _, _, _ => rfl
  | fuel + 1, t, o₁, o₂, n, hbyte, hfit => by
    unfold Layout.readF
    unfold FitsRead at hfit
    cases hrt : L.resolve t with
    | vec k e =>
      rw [hrt] at hfit; dsimp only at hfit ⊢
      cases hre : L.resolve e with
      | int w =>
        rw [hre] at hfit
        cases w with
        | zero =>
          cases hi : L.info e with
          | error _ => rfl
          | ok info =>
            simp only [bind, Except.bind]
            congr 1
            refine array_mapM_congr (Array.range k) fun i hmem => ?_
            have hik : i < k := by simpa using hmem
            obtain ⟨hle, hfe⟩ := hfit info hi i hik
            exact readF_congr L d₁ s₁ d₂ s₂ fuel e (o₁ + i * info.size) (o₂ + i * info.size)
              (n - i * info.size) (fun j hj => by
                have := hbyte (i * info.size + j) (by omega)
                rwa [← Nat.add_assoc, ← Nat.add_assoc] at this) hfe
        | succ w =>
          cases w with
          | zero =>
            have h1 : (0 : Nat) + 1 = 1 := rfl
            simp only [h1] at hfit ⊢
            congr 1; congr 1
            apply Array.ext
            · simp
            · intro i h1 h2
              simp only [Array.getElem_map, Array.getElem_range]
              have hij : i / 8 < n := by
                have hk : i < k := by simpa using h1
                omega
              obtain ⟨hp, hu, hd⟩ := hbyte (i / 8) hij
              rw [hp, hu]
              cases hsp : (s₂.get! (o₂ + i / 8) == stPoison)
              · cases hsu : (s₂.get! (o₂ + i / 8) == stUndef)
                · simp only [Bool.false_eq_true, ite_false]
                  have hne1 : s₁.get! (o₁ + i / 8) ≠ stPoison := beq_eq_false_iff_ne.mp (hp.trans hsp)
                  have hne2 : s₁.get! (o₁ + i / 8) ≠ stUndef := beq_eq_false_iff_ne.mp (hu.trans hsu)
                  rw [hd hne1 hne2]
                · rfl
              · rfl
          | succ w =>
            cases hi : L.info e with
            | error _ => rfl
            | ok info =>
              simp only [bind, Except.bind]
              congr 1
              refine array_mapM_congr (Array.range k) fun i hmem => ?_
              have hik : i < k := by simpa using hmem
              obtain ⟨hle, hfe⟩ := hfit info hi i hik
              exact readF_congr L d₁ s₁ d₂ s₂ fuel e (o₁ + i * info.size) (o₂ + i * info.size)
                (n - i * info.size) (fun j hj => by
                  have := hbyte (i * info.size + j) (by omega)
                  rwa [← Nat.add_assoc, ← Nat.add_assoc] at this) hfe
      | _ =>
        rw [hre] at hfit; dsimp only at hfit ⊢
        cases hi : L.info e with
        | error _ => rfl
        | ok info =>
          simp only [bind, Except.bind]
          congr 1
          refine array_mapM_congr (Array.range k) fun i hmem => ?_
          have hik : i < k := by simpa using hmem
          obtain ⟨hle, hfe⟩ := hfit info hi i hik
          exact readF_congr L d₁ s₁ d₂ s₂ fuel e (o₁ + i * info.size) (o₂ + i * info.size)
            (n - i * info.size) (fun j hj => by
              have := hbyte (i * info.size + j) (by omega)
              rwa [← Nat.add_assoc, ← Nat.add_assoc] at this) hfe
    | arr k e =>
      rw [hrt] at hfit; dsimp only at hfit ⊢
      cases hi : L.info e with
      | error _ => rfl
      | ok info =>
        simp only [bind, Except.bind]
        congr 1
        refine array_mapM_congr (Array.range k) fun i hmem => ?_
        have hik : i < k := by simpa using hmem
        obtain ⟨hle, hfe⟩ := hfit info hi i hik
        exact readF_congr L d₁ s₁ d₂ s₂ fuel e (o₁ + i * info.alloc) (o₂ + i * info.alloc)
          (n - i * info.alloc) (fun j hj => by
            have := hbyte (i * info.alloc + j) (by omega)
            rwa [← Nat.add_assoc, ← Nat.add_assoc] at this) hfe
    | struct fs packed =>
      rw [hrt] at hfit; dsimp only at hfit ⊢
      cases ho : L.fieldOffsets fs packed with
      | error _ => rfl
      | ok offs =>
        simp only [bind, Except.bind]
        congr 1
        refine list_mapM_congr (fs.zip offs) fun p hp => ?_
        obtain ⟨hle, hfp⟩ := hfit offs ho p hp
        exact readF_congr L d₁ s₁ d₂ s₂ fuel p.1 (o₁ + p.2) (o₂ + p.2) (n - p.2) (fun j hj => by
          have := hbyte (p.2 + j) (by omega)
          rwa [← Nat.add_assoc, ← Nat.add_assoc] at this) hfp
    | int w =>
      rw [hrt] at hfit; dsimp only at hfit ⊢
      have hp := anyEq_congr_iff s₁ s₂ o₁ o₂ stPoison (leafSize (.int w)) (fun j hj => (hbyte j (by omega)).1)
      have hu := anyEq_congr_iff s₁ s₂ o₁ o₂ stUndef (leafSize (.int w)) (fun j hj => (hbyte j (by omega)).2.1)
      rw [hp, hu]
      cases hpf : anyEq s₂ o₂ stPoison (leafSize (.int w))
      · cases huf : anyEq s₂ o₂ stUndef (leafSize (.int w))
        · simp only [Bool.false_eq_true, ite_false, readLeaf]
          have hbyte_data : ∀ j < (w + 7) / 8, d₁.get! (o₁ + j) = d₂.get! (o₂ + j) := fun j hj => by
            have h1 := anyEq_false_get s₁ o₁ stPoison _ (hp.trans hpf) j hj
            have h2 := anyEq_false_get s₁ o₁ stUndef _ (hu.trans huf) j hj
            exact (hbyte j (by simp [leafSize] at hfit; omega)).2.2 h1 h2
          by_cases hw64 : w ≤ 64
          · simp only [hw64, ite_true]
            rw [getLE_congr d₁ d₂ o₁ o₂ ((w + 7) / 8) hbyte_data]
          · simp only [hw64, ite_false]
            by_cases hw128 : w ≤ 128
            · simp only [hw128, ite_true]
              have hlo : getLE d₁ o₁ 8 = getLE d₂ o₂ 8 :=
                getLE_congr d₁ d₂ o₁ o₂ 8 fun j hj => hbyte_data j (by omega)
              have hhi : getLE d₁ (o₁ + 8) ((w + 7) / 8 - 8) = getLE d₂ (o₂ + 8) ((w + 7) / 8 - 8) :=
                getLE_congr d₁ d₂ (o₁ + 8) (o₂ + 8) ((w + 7) / 8 - 8) fun j hj => by
                  have := hbyte_data (8 + j) (by omega)
                  rwa [← Nat.add_assoc, ← Nat.add_assoc] at this
              rw [hlo, hhi]
            · simp only [hw128, ite_false]
        · simp only [ite_true]
      · simp only [ite_true]
    | float k =>
      rw [hrt] at hfit; dsimp only at hfit ⊢
      have hp := anyEq_congr_iff s₁ s₂ o₁ o₂ stPoison (leafSize (.float k)) (fun j hj => (hbyte j (by omega)).1)
      have hu := anyEq_congr_iff s₁ s₂ o₁ o₂ stUndef (leafSize (.float k)) (fun j hj => (hbyte j (by omega)).2.1)
      rw [hp, hu]
      cases hpf : anyEq s₂ o₂ stPoison (leafSize (.float k))
      · cases huf : anyEq s₂ o₂ stUndef (leafSize (.float k))
        · simp only [Bool.false_eq_true, ite_false, readLeaf]
          have hd : getLE d₁ o₁ (k.bits / 8) = getLE d₂ o₂ (k.bits / 8) :=
            getLE_congr d₁ d₂ o₁ o₂ (k.bits / 8) fun j hj => by
              have h1 := anyEq_false_get s₁ o₁ stPoison _ (hp.trans hpf) j hj
              have h2 := anyEq_false_get s₁ o₁ stUndef _ (hu.trans huf) j hj
              exact (hbyte j (by simp [leafSize] at hfit; omega)).2.2 h1 h2
          rw [hd]
        · rfl
      · rfl
    | ptr pt sp =>
      rw [hrt] at hfit; dsimp only at hfit ⊢
      have hp := anyEq_congr_iff s₁ s₂ o₁ o₂ stPoison (leafSize (.ptr pt sp)) (fun j hj => (hbyte j (by omega)).1)
      have hu := anyEq_congr_iff s₁ s₂ o₁ o₂ stUndef (leafSize (.ptr pt sp)) (fun j hj => (hbyte j (by omega)).2.1)
      rw [hp, hu]
      cases hpf : anyEq s₂ o₂ stPoison (leafSize (.ptr pt sp))
      · cases huf : anyEq s₂ o₂ stUndef (leafSize (.ptr pt sp))
        · simp only [Bool.false_eq_true, ite_false, readLeaf]
          have hd : getLE d₁ o₁ 8 = getLE d₂ o₂ 8 :=
            getLE_congr d₁ d₂ o₁ o₂ 8 fun j hj => by
              have h1 := anyEq_false_get s₁ o₁ stPoison _ (hp.trans hpf) j hj
              have h2 := anyEq_false_get s₁ o₁ stUndef _ (hu.trans huf) j hj
              exact (hbyte j (by simp [leafSize] at hfit; omega)).2.2 h1 h2
          rw [hd]
        · simp only [Bool.false_eq_true, ite_false, ite_true]
      · simp only [ite_true]
    | void | label | metadata | func _ _ _ | named _ => rfl

theorem decode_congr (L : Layout) (t : Ty) (d₁ s₁ d₂ s₂ : ByteArray) (o₁ o₂ n : Nat)
    (hbyte : ∀ j < n,
      (s₁.get! (o₁ + j) == stPoison) = (s₂.get! (o₂ + j) == stPoison) ∧
      (s₁.get! (o₁ + j) == stUndef) = (s₂.get! (o₂ + j) == stUndef) ∧
      (s₁.get! (o₁ + j) ≠ stPoison → s₁.get! (o₁ + j) ≠ stUndef →
        d₁.get! (o₁ + j) = d₂.get! (o₂ + j)))
    (hfit : FitsRead L layoutFuel t n) :
    L.decode t d₁ s₁ o₁ = L.decode t d₂ s₂ o₂ :=
  readF_congr L d₁ s₁ d₂ s₂ layoutFuel t o₁ o₂ n hbyte hfit

/-! ## `EvalOp` and `evalSem` -/

/-- Primitive operations of `evalSem`, mirroring `Eval.POp` (value instructions, typed
memory encode/decode helpers, and branch/switch terminators). -/
inductive EvalOp where
  | ibin (op : BinOp) (fl : Flags) (lane : Ty) (approx : Bool)
  | fbin (op : BinOp) (fl : Flags) (k : FKind) (approx : Bool)
  | fneg (fl : Flags) (k : FKind) (approx : Bool)
  | icmp (p : ICmp) (lane : Ty) (approx : Bool)
  | fcmp (p : FCmp) (fl : Flags) (k : FKind) (approx : Bool)
  | freeze (approx : Bool)
  | select (pz : Val) (approx : Bool)
  | cast (op : CastOp) (fl : Flags) (src dst : Ty) (pz : Val) (approx : Bool)
  | gep (srcTy : Ty) (fl : Flags) (pz : Val) (approx : Bool)
  | extractelement (pz : Val) (approx : Bool)
  | insertelement (pz : Val) (approx : Bool)
  | shufflevector (mask : Shuf) (ud : Val) (approx : Bool)
  | extractvalue (idx : List Nat) (approx : Bool)
  | insertvalue (idx : List Nat) (approx : Bool)
  | ext (name : String) (rty : Ty) (approx : Bool)
  | decode (ty : Ty) (n : Nat)
  | encode (ty : Ty) (n : Nat)
  | fault (f : Fault)
  | condbr
  | switch (cases : List UInt64)
  deriving Repr

/-- A scalar integer zero of valid width (`1 ≤ w ≤ 64`). -/
def isZeroInt : Val → Bool
  | .int w b => Concrete.okW w && b == 0
  | _ => false

/-- Pointer address decoder for `TaintNIFull.Sem.addr`: null (`alloc = 0`) and non-pointers
return `none`. -/
def evalAddr : Val → Option (Nat × Int)
  | .ptr _ p => if p.alloc = 0 then none else some (p.alloc, p.off)
  | _ => none

/-- Index of the first matching `switch` case value. -/
def findValIdx (b : UInt64) : List UInt64 → Option Nat
  | [] => none
  | k :: ks => if k == b then some 0 else (findValIdx b ks).map (· + 1)

/-- Is `op` a pointer-provenance-preserving cast (ptr-to-ptr `bitcast` or `addrspacecast`)? -/
def isPtrCast (op : CastOp) (src dst : Ty) : Bool :=
  match op with
  | .bitcast => Eval.isPtrTy src && Eval.isPtrTy dst
  | .addrspacecast => true
  | _ => false

/-- Deterministic concrete semantics of one `EvalOp`, matching `Eval.step` with `Concrete.ops L ftz`
(and treating scalar integer division by zero as immediate `.divByZero` regardless of dividend). -/
def evalOpDet (L : Layout) (ftz : Bool) (ctx : ThreadCtx) (k : EvalOp) (vs : List Val) : R Val :=
  let ops := Concrete.ops L ftz
  match k with
  | .ibin op fl lane _ =>
    match vs with
    | [x, y] =>
      if Eval.isDiv op && isZeroInt y then .error .divByZero
      else if Eval.isUnset x || Eval.isUnset y then
        .error (.unsupported "use of a local before its definition")
      else match x, y with
        | .int .., .int .. => Concrete.ibin op fl x y
        | _, _ => Eval.lift2 (Eval.ibinLane ops op fl lane) x y
    | _ => .error (.unsupported "ibin arity")
  | .fbin op fl fk _ =>
    match vs with
    | [x, y] =>
      if Eval.isUnset x || Eval.isUnset y then
        .error (.unsupported "use of a local before its definition")
      else match x, y with
        | .flt .., .flt .. => Concrete.fbin ftz op fk x y
        | _, _ => Eval.lift2 (Eval.fbinLane ops op fl fk) x y
    | _ => .error (.unsupported "fbin arity")
  | .fneg fl fk _ =>
    match vs with
    | [x] =>
      if Eval.isUnset x then .error (.unsupported "use of a local before its definition")
      else Eval.lift1 (fun v => match v with
        | .poison _ => pure (.poison (.float fk))
        | _ => ops.fneg fl fk (Eval.choose v)) x
    | _ => .error (.unsupported "fneg arity")
  | .icmp pr lane _ =>
    match vs with
    | [x, y] =>
      if Eval.isUnset x || Eval.isUnset y then
        .error (.unsupported "use of a local before its definition")
      else match x, y with
        | .int .., .int .. => Concrete.icmp pr x y
        | _, _ => Eval.lift2 (Eval.icmpLane ops pr lane) x y
    | _ => .error (.unsupported "icmp arity")
  | .fcmp pr fl fk _ =>
    match vs with
    | [x, y] =>
      if Eval.isUnset x || Eval.isUnset y then
        .error (.unsupported "use of a local before its definition")
      else Eval.lift2 (Eval.fcmpLane ops pr fl fk) x y
    | _ => .error (.unsupported "fcmp arity")
  | .freeze _ =>
    match vs with
    | [x] =>
      if Eval.isUnset x then .error (.unsupported "use of a local before its definition")
      else Eval.freezeVal x
    | _ => .error (.unsupported "freeze arity")
  | .select pz _ =>
    match vs with
    | [c, t, f] =>
      if Eval.isUnset c then .error (.unsupported "use of a local before its definition")
      else Eval.selectVal c t f pz
    | _ => .error (.unsupported "select arity")
  | .cast op fl src dst pz _ =>
    match vs with
    | [x] =>
      if Eval.isUnset x then .error (.unsupported "use of a local before its definition")
      else Eval.castVal ops op fl src dst pz x
    | _ => .error (.unsupported "cast arity")
  | .gep srcTy _ pz _ =>
    match vs with
    | b :: is =>
      if Eval.isUnset b || is.any Eval.isUnset then
        .error (.unsupported "use of a local before its definition")
      else if Eval.isPoison b || is.any Eval.isPoison then pure pz
      else match b with
        | .undef _ =>
          if is.any Eval.hasPoison then Concrete.gep L srcTy b (is.toArray.map Eval.choose)
          else pure (Eval.undefOf pz)
        | _ => Concrete.gep L srcTy b (is.toArray.map Eval.choose)
    | [] => .error (.unsupported "gep arity")
  | .extractelement pz _ =>
    match vs with
    | [v, iv] =>
      match v with
      | .vec es => match iv with
        | .poison _ => pure pz
        | _ => match Eval.indexOf iv with
          | some idx => pure (es.getD idx pz)
          | none => .error (.unsupported "extractelement index")
      | _ => .error (.unsupported "extractelement of a non-vector")
    | _ => .error (.unsupported "extractelement arity")
  | .insertelement pz _ =>
    match vs with
    | [v, e, iv] =>
      if Eval.isUnset v || Eval.isUnset e || Eval.isUnset iv then
        .error (.unsupported "use of a local before its definition")
      else match v with
      | .vec es => match iv with
        | .poison _ => pure pz
        | _ => match Eval.indexOf iv with
          | some idx => pure (if idx < es.size then .vec (es.set! idx e) else pz)
          | none => .error (.unsupported "insertelement index")
      | _ => .error (.unsupported "insertelement into a non-vector")
    | _ => .error (.unsupported "insertelement arity")
  | .shufflevector mask ud _ =>
    match vs with
    | [.vec as, .vec bs] =>
      match Eval.shuffleVal as bs mask ud with
      | some v => pure v
      | none => .error (.unsupported "shufflevector mask out of range")
    | _ => .error (.unsupported "shufflevector of non-vectors")
  | .extractvalue idx _ =>
    match vs with
    | [a] => Eval.extractVal a idx
    | _ => .error (.unsupported "extractvalue arity")
  | .insertvalue idx _ =>
    match vs with
    | [a, e] =>
      if Eval.isUnset a || Eval.isUnset e then
        .error (.unsupported "use of a local before its definition")
      else Eval.insertVal a idx e
    | _ => .error (.unsupported "insertvalue arity")
  | .ext name rty _ =>
    if vs.any Eval.isUnset then .error (.unsupported "use of a local before its definition")
    else
      let ud := !name.startsWith "air.simdgroup_matrix" && vs.any Eval.hasUndef
      match Concrete.call L ftz ctx name rty (if ud then vs.toArray.map Eval.choose else vs.toArray) {} with
      | .ok (some v, _) => pure v
      | .ok (none, _) => .error (.unsupported s!"void ext call @{name}")
      | .error f => .error f
  | .decode ty n =>
    match vs with
    | [raw] =>
      match unpackBytes L n raw with
      | some (d, s) => L.decode ty d s 0
      | none => .error (.unsupported "decode: malformed byte buffer")
    | _ => .error (.unsupported "decode arity")
  | .encode ty n =>
    match vs with
    | [v] =>
      if Eval.isUnset v then .error (.unsupported "use of a local before its definition")
      else match L.encode ty v n with
        | .ok (d, s) => pure (decBytes L n ((List.range n).map fun i => (d.get! i, s.get! i)))
        | .error f => .error f
    | _ => .error (.unsupported "encode arity")
  | .fault f => .error f
  | .condbr => .error (.unsupported "condbr used as op")
  | .switch _ => .error (.unsupported "switch used as op")

/-- Operations whose result is left to the oracle (`.ok none`): approximate operations,
`freeze` of poison/undef, and non-provenance-preserving operations observing undef. -/
def isUndet (k : EvalOp) (vs : List Val) : Bool :=
  match k with
  | .ibin _ _ _ ap | .fbin _ _ _ ap | .fneg _ _ ap | .icmp _ _ ap | .fcmp _ _ _ ap =>
    ap || vs.any Eval.hasUndef
  | .freeze ap => ap || vs.any Eval.hasPoisonOrUndef
  | .select _ ap | .gep _ _ _ ap | .shufflevector _ _ ap | .extractvalue _ ap | .insertvalue _ ap =>
    ap
  | .cast op _ src dst _ ap => ap || (!isPtrCast op src dst && vs.any Eval.hasUndef)
  | .extractelement _ ap => ap || (vs[1]?.map Eval.hasUndef).getD false
  | .insertelement _ ap => ap || (vs[2]?.map Eval.hasUndef).getD false
  | .ext name _ ap => ap || (!name.startsWith "air.simdgroup_matrix" && vs.any Eval.hasUndef)
  | .decode .. | .encode .. | .fault .. | .condbr | .switch .. => false

/-- Terminator target selection for `condbr` and `switch`. -/
def evalTsel : EvalOp → Val → Except Fault Nat
  | .condbr, .int _ b => .ok (if b &&& 1 != 0 then 0 else 1)
  | .condbr, x =>
    if Eval.isUnset x then .error (.unsupported "use of a local before its definition")
    else .error (.poisonUse "branch condition")
  | .switch cases, .int _ b => .ok ((findValIdx b cases).elim 0 (· + 1))
  | .switch cases, .wide _ lo hi => .ok (if hi == 0 then (findValIdx lo cases).elim 0 (· + 1) else 0)
  | .switch _, x =>
    if Eval.isUnset x then .error (.unsupported "use of a local before its definition")
    else .error (.poisonUse "switch condition")
  | _, _ => .error (.unsupported "non-terminator op in tsel")

/-- Pointer provenance rule for `TaintNIFull.Sem.prov`. -/
def evalProv : EvalOp → Option (List Nat)
  | .gep _ _ pz ap => if !ap && (evalAddr pz).isNone then some [0] else none
  | .cast op _ src dst _ ap => if !ap && isPtrCast op src dst then some [0] else none
  | .select pz ap => if !ap && (evalAddr pz).isNone then some [1, 2] else none
  | _ => none

/-- The `TaintNIFull.Sem` instance built directly from `Eval` and `Concrete.ops`. -/
def evalSem (L : Layout) (ftz : Bool) (ctx : ThreadCtx) (sizes : Nat → Int) :
    TaintNIFull.Sem Val (UInt8 × UInt8) EvalOp Fault where
  sem k vs :=
    match evalOpDet L ftz ctx k vs with
    | .error f => .error f
    | .ok v => if isUndet k vs then .ok none else .ok (some v)
  tsel := evalTsel
  addr := evalAddr
  size := sizes
  enc := encBytes L
  dec := decBytes L
  stF _ _ := none
  prov := evalProv

/-! ## `evalSem_ok`: encoding length and pointer provenance soundness -/

private theorem evalAddr_undefOf_none {v : Val} (h : evalAddr v = none) :
    evalAddr (Eval.undefOf v) = none := by
  cases v with
  | ptr _ p => exact h
  | agg es => obtain ⟨es', heq⟩ := Eval.undefOf_agg es; rw [heq]; rfl
  | _ => rfl

private theorem gep1_allocOf {L : Layout} {src : Ty} {b : Val} {idx : Array Val} {v : Val}
    (h : Concrete.gep1 L src b idx = .ok v) :
    (evalAddr b).map Prod.fst = (evalAddr v).map Prod.fst := by
  unfold Concrete.gep1 at h
  cases b with
  | ptr as p =>
    simp only [bind, Except.bind] at h
    split at h
    · cases h
    · split at h
      · cases h
      · simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h
        by_cases h0 : p.alloc = 0 <;> simp [evalAddr, h0]
  | _ => simp [Concrete.unsup] at h

private theorem gep_allocOf {L : Layout} {src : Ty} {b : Val} {idx : Array Val} {v : Val}
    (h : Concrete.gep L src b idx = .ok v) :
    (evalAddr v).map Prod.fst = none ∨ (evalAddr b).map Prod.fst = (evalAddr v).map Prod.fst := by
  unfold Concrete.gep Concrete.gepWith at h
  split at h
  · exact .inr (gep1_allocOf h)
  · split at h
    · simp [Concrete.unsup] at h
    · simp only [bind, Except.bind, pure, Except.pure] at h
      split at h
      · cases h
      · simp only [Except.ok.injEq] at h
        subst h
        exact .inl rfl

private theorem addrspacecast_allocOf {dst : Ty} {x v : Val}
    (h : Eval.lift1 (fun u => match u with
      | .poison _ => pure (.poison (Eval.laneOf dst))
      | _ => Concrete.pcast .addrspacecast (Eval.laneOf dst) (Eval.choose u)) x = .ok v) :
    (evalAddr v).map Prod.fst = none ∨ (evalAddr x).map Prod.fst = (evalAddr v).map Prod.fst := by
  cases x with
  | vec es =>
    simp only [Eval.lift1, Functor.map, Except.map] at h
    split at h
    · cases h
    · cases h; left; rfl
  | poison _ =>
    simp only [Eval.lift1, pure, Except.pure, Except.ok.injEq] at h
    subst h; left; rfl
  | undef t =>
    simp only [Eval.lift1, Eval.choose] at h
    cases t with
    | ptr pt as =>
      simp only [Eval.zeroLeaf, Option.getD_some, Concrete.pcast] at h
      cases hld : Eval.laneOf dst with
      | ptr _ as' =>
        rw [hld] at h
        simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h; left; simp [evalAddr, Ptr.null]
      | _ => rw [hld] at h; simp [Concrete.unsup] at h
    | int w =>
      simp only [Eval.zeroLeaf] at h
      split at h <;> try split at h
      all_goals
        simp only [Option.getD_some, Option.getD_none, Concrete.pcast] at h
        cases hld : Eval.laneOf dst <;> rw [hld] at h <;> simp [Concrete.unsup] at h
    | _ =>
      simp only [Eval.zeroLeaf, Option.getD_some, Option.getD_none, Concrete.pcast] at h
      cases hld : Eval.laneOf dst <;> rw [hld] at h <;> simp [Concrete.unsup] at h
  | ptr as p =>
    simp only [Eval.lift1, Eval.choose, Concrete.pcast] at h
    cases hld : Eval.laneOf dst with
    | ptr _ as' =>
      rw [hld] at h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h; right; simp [evalAddr]
    | _ => rw [hld] at h; simp [Concrete.unsup] at h
  | agg es =>
    obtain ⟨es', heq⟩ := Eval.choose_agg es
    simp only [Eval.lift1, heq, Concrete.pcast] at h
    cases hld : Eval.laneOf dst <;> rw [hld] at h <;> simp [Concrete.unsup] at h
  | _ =>
    simp only [Eval.lift1, Eval.choose, Concrete.pcast] at h
    cases hld : Eval.laneOf dst <;> rw [hld] at h <;> simp [Concrete.unsup] at h

/-- `evalSem` satisfies `TaintNIFull.SemOK`: encoded byte length is always `n`, and GEP,
ptr-to-ptr `bitcast`, `addrspacecast` and `select` preserve pointer provenance. -/
theorem evalSem_ok (L : Layout) (ftz : Bool) (ctx : ThreadCtx) (sizes : Nat → Int) :
    TaintNIFull.SemOK (evalSem L ftz ctx sizes) where
  enc_len := encBytes_length L
  prov_sound := by
    intro k is vs r hp hs
    cases k with
    | gep srcTy fl pz ap =>
      simp only [evalSem, evalProv] at hp hs
      split at hp
      · next hc =>
        simp only [Option.some.injEq] at hp; subst hp
        simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at hc
        obtain ⟨rfl, hpz⟩ := hc
        cases hdet : evalOpDet L ftz ctx (.gep srcTy fl pz false) vs with
        | error _ => rw [hdet] at hs; cases hs
        | ok v =>
          rw [hdet] at hs
          simp only [isUndet, Bool.false_eq_true, ite_false, Except.ok.injEq] at hs
          subst hs
          refine ⟨v, rfl, ?_⟩
          cases vs with
          | nil => simp [evalOpDet] at hdet
          | cons b rest =>
            simp only [evalOpDet] at hdet
            split at hdet
            · cases hdet
            · split at hdet
              · simp only [pure, Except.pure, Except.ok.injEq] at hdet
                subst hdet
                left; simp [TaintNIFull.Sem.allocOf, evalSem, hpz]
              · cases b with
                | undef _ =>
                  dsimp only at hdet
                  split at hdet
                  · rcases gep_allocOf hdet with hnone | heq
                    · left; simp [TaintNIFull.Sem.allocOf, evalSem, hnone]
                    · right; exact ⟨0, by simp, _, rfl, heq⟩
                  · simp only [pure, Except.pure, Except.ok.injEq] at hdet
                    subst hdet
                    left; simp [TaintNIFull.Sem.allocOf, evalSem, evalAddr_undefOf_none hpz]
                | _ =>
                  dsimp only at hdet
                  rcases gep_allocOf hdet with hnone | heq
                  · left; simp [TaintNIFull.Sem.allocOf, evalSem, hnone]
                  · right; exact ⟨0, by simp, _, rfl, heq⟩
      · cases hp
    | cast op fl src dst pz ap =>
      simp only [evalSem, evalProv] at hp hs
      split at hp
      · next hc =>
        simp only [Option.some.injEq] at hp; subst hp
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
        obtain ⟨rfl, hpc⟩ := hc
        cases hdet : evalOpDet L ftz ctx (.cast op fl src dst pz false) vs with
        | error _ => rw [hdet] at hs; cases hs
        | ok v =>
          rw [hdet] at hs
          simp only [isUndet, hpc, Bool.not_true, Bool.false_and, Bool.or_false,
            Bool.false_eq_true, ite_false, Except.ok.injEq] at hs
          subst hs
          refine ⟨v, rfl, ?_⟩
          cases vs with
          | nil => simp [evalOpDet] at hdet
          | cons x rest =>
            cases rest with
            | cons _ _ => simp [evalOpDet] at hdet
            | nil =>
              simp only [evalOpDet] at hdet
              split at hdet
              · cases hdet
              · cases op with
                | bitcast =>
                  have hpc' : Eval.isPtrTy src = true ∧ Eval.isPtrTy dst = true := by
                    simpa [isPtrCast] using hpc
                  simp only [Eval.castVal, hpc'.1, hpc'.2, Bool.and_true, ite_true, pure,
                    Except.pure, Except.ok.injEq] at hdet
                  subst hdet
                  right; exact ⟨0, by simp, x, rfl, rfl⟩
                | addrspacecast =>
                  simp only [Eval.castVal, Concrete.ops] at hdet
                  rcases addrspacecast_allocOf hdet with h0 | h1
                  · exact .inl h0
                  · exact .inr ⟨0, by simp, x, rfl, h1⟩
                | _ => simp [isPtrCast] at hpc
      · cases hp
    | select pz ap =>
      simp only [evalSem, evalProv] at hp hs
      split at hp
      · next hc =>
        simp only [Option.some.injEq] at hp; subst hp
        simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at hc
        obtain ⟨rfl, hpz⟩ := hc
        cases hdet : evalOpDet L ftz ctx (.select pz false) vs with
        | error _ => rw [hdet] at hs; cases hs
        | ok v =>
          rw [hdet] at hs
          simp only [isUndet, Bool.false_eq_true, ite_false, Except.ok.injEq] at hs
          subst hs
          refine ⟨v, rfl, ?_⟩
          match vs with
          | [c, t, f] =>
            simp only [evalOpDet] at hdet
            split at hdet
            · cases hdet
            · unfold Eval.selectVal at hdet
              cases c with
              | int _ b =>
                simp only [pure, Except.pure, Except.ok.injEq] at hdet
                subst hdet
                split
                · exact .inr ⟨1, by simp, t, rfl, rfl⟩
                · exact .inr ⟨2, by simp, f, rfl, rfl⟩
              | poison _ =>
                simp only [pure, Except.pure, Except.ok.injEq] at hdet
                subst hdet
                exact .inl (by simp [TaintNIFull.Sem.allocOf, evalSem, hpz])
              | undef _ =>
                simp only [pure, Except.pure, Except.ok.injEq] at hdet
                subst hdet
                exact .inr ⟨2, by simp, f, rfl, rfl⟩
              | vec cs =>
                cases t <;> cases f <;> simp only at hdet
                all_goals first
                  | cases hdet
                  | (split at hdet
                     · simp only [Functor.map, Except.map] at hdet
                       split at hdet
                       · cases hdet
                       · cases hdet; exact .inl rfl
                     · cases hdet)
              | _ => cases hdet
          | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp [evalOpDet] at hdet
      · cases hp
    | _ => simp [evalSem, evalProv] at hp

/-! ## `evalDeps`: fault operand dependencies -/

private theorem binS_divByZero_zero {op : BinOp} {fl : IntSpec.IntFlags} {w : Nat} {a b : UInt64}
    (h : Int.V.binS op fl w a b = .error .divByZero) : b = 0 := by
  cases op with
  | udiv =>
    simp only [Int.V.binS] at h; unfold Int.udiv at h
    split at h
    · assumption
    · split at h <;> cases h
  | urem =>
    simp only [Int.V.binS] at h; unfold Int.urem at h
    split at h
    · assumption
    · cases h
  | sdiv =>
    simp only [Int.V.binS] at h; unfold Int.sdiv at h
    split at h
    · assumption
    · split at h
      · cases h
      · split at h <;> cases h
  | srem =>
    simp only [Int.V.binS] at h; unfold Int.srem at h
    split at h
    · assumption
    · split at h <;> cases h
  | add => simp only [Int.V.binS] at h; unfold Int.add at h; dsimp only at h; split at h <;> cases h
  | sub => simp only [Int.V.binS] at h; unfold Int.sub at h; dsimp only at h; split at h <;> cases h
  | mul => simp only [Int.V.binS] at h; unfold Int.mul at h; dsimp only at h; split at h <;> (split at h <;> cases h)
  | shl => simp only [Int.V.binS] at h; unfold Int.shl at h; dsimp only at h; split at h <;> (try split at h) <;> cases h
  | lshr => simp only [Int.V.binS] at h; unfold Int.lshr at h; dsimp only at h; split at h <;> (try split at h) <;> cases h
  | ashr => simp only [Int.V.binS] at h; unfold Int.ashr at h; split at h <;> (try split at h) <;> cases h
  | and => simp only [Int.V.binS] at h; unfold Int.and at h; cases h
  | or => simp only [Int.V.binS] at h; unfold Int.or at h; cases h
  | xor => simp only [Int.V.binS] at h; unfold Int.xor at h; cases h
  | fadd | fsub | fmul | fdiv | frem => simp only [Int.V.binS] at h; cases h

private theorem concrete_ibin_divByZero {op : BinOp} {fl : Flags} {x : Val} {w : Nat} {b : UInt64}
    (h : Concrete.ibin op fl x (.int w b) = .error .divByZero) : isZeroInt (.int w b) = true := by
  unfold Concrete.ibin at h
  cases x with
  | int w' a =>
    simp only at h
    split at h
    · next hc =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨rfl, hok⟩ := hc
      have hb := binS_divByZero_zero h
      subst hb
      simp [isZeroInt, hok]
    · simp [Concrete.unsup] at h
  | _ => simp [Concrete.unsup] at h

private theorem ibin_divByZero_zero {L : Layout} {ftz : Bool} {ctx : ThreadCtx}
    {op : BinOp} {fl : Flags} {lane : Ty} {ap : Bool} {x : Val} {w : Nat} {b : UInt64}
    (hd : Eval.isDiv op = true)
    (h : evalOpDet L ftz ctx (.ibin op fl lane ap) [x, .int w b] = .error .divByZero) :
    isZeroInt (.int w b) = true := by
  simp only [evalOpDet, hd, Bool.true_and] at h
  split at h
  · assumption
  · split at h
    · cases h
    · cases x with
      | int w' a => exact concrete_ibin_divByZero h
      | vec _ => simp [Eval.lift2, throw, throwThe, MonadExceptOf.throw] at h
      | poison _ => simp [Eval.lift2, Eval.ibinLane, pure, Except.pure] at h
      | _ =>
        simp only [Eval.lift2, Eval.ibinLane, Concrete.ops] at h
        exact concrete_ibin_divByZero h

/-- Fault dependencies of `evalSem`: scalar division by zero depends only on operand `[1]` (the
divisor), `sdiv`/`srem` overflow on `[0, 1]`, and every other fault on all operands. -/
def evalDeps (L : Layout) (ftz : Bool) (ctx : ThreadCtx) (sizes : Nat → Int) :
    MonitorSound.Deps (evalSem L ftz ctx sizes) where
  dep k vs f :=
    match k, vs, f with
    | .ibin op _ _ _, [_, .int _ _], .divByZero => if Eval.isDiv op then [1] else [0, 1]
    | .ibin _ _ _ _, [_, _], .divOverflow => [0, 1]
    | _, vs, _ => List.range vs.length
  sound := by
    intro k vs ws f hsem hlen hdep
    have hdet : evalOpDet L ftz ctx k vs = .error f := by
      simp only [evalSem] at hsem
      cases h : evalOpDet L ftz ctx k vs with
      | error e => rw [h] at hsem; cases hsem; rfl
      | ok v => rw [h] at hsem; cases hu : isUndet k vs <;> simp [hu] at hsem
    have hfull (heq : ∀ i < vs.length, vs[i]? = ws[i]?) :
        (evalSem L ftz ctx sizes).sem k ws = .error f := by
      have hvw : vs = ws := List.ext_getElem? fun i => by
        by_cases hi : i < vs.length
        · exact heq i hi
        · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
      rwa [← hvw]
    cases k with
    | ibin op fl lane ap =>
      match vs with
      | [x, y] =>
        cases y with
        | int w b =>
          cases f with
          | divByZero =>
            cases hd : Eval.isDiv op with
            | true =>
              match ws with
              | [x', y'] =>
                have hy : (some (.int w b) : Option Val) = some y' := hdep 1 (by simp [hd])
                simp only [Option.some.injEq] at hy
                subst hy
                have hz := ibin_divByZero_zero hd hdet
                simp [evalSem, evalOpDet, hd, hz]
              | [] | [_] | _ :: _ :: _ :: _ => simp at hlen
            | false =>
              refine hfull fun i hi => hdep i ?_
              simp only [List.length_cons, List.length_nil] at hi
              simp only [hd, Bool.false_eq_true, ite_false, List.mem_cons, List.not_mem_nil, or_false]
              omega
          | divOverflow =>
            refine hfull fun i hi => hdep i ?_
            simp only [List.length_cons, List.length_nil] at hi
            simp only [List.mem_cons, List.not_mem_nil, or_false]
            omega
          | _ => exact hfull fun i hi => hdep i (List.mem_range.2 hi)
        | _ =>
          cases f with
          | divOverflow =>
            refine hfull fun i hi => hdep i ?_
            simp only [List.length_cons, List.length_nil] at hi
            simp only [List.mem_cons, List.not_mem_nil, or_false]
            omega
          | _ => exact hfull fun i hi => hdep i (List.mem_range.2 hi)
      | [] | [_] | _ :: _ :: _ :: _ =>
        exact hfull fun i hi => hdep i (by simpa using List.mem_range.2 hi)
    | _ =>
      exact hfull fun i hi => hdep i (List.mem_range.2 hi)

/-! ## `regions_ok`: `IR.CFG.regions` satisfies `TaintNIFull.RegionsOK` -/

/-- CFG successor graph of a `TaintNIFull.Prog`. -/
def progGraph {K : Type} (P : TaintNIFull.Prog K) : IR.CFG.Graph :=
  (P.map fun b => b.term.succ.toArray).toArray

/-- CFG exit-block flags of a `TaintNIFull.Prog`. -/
def progExits {K : Type} (P : TaintNIFull.Prog K) : Array Bool :=
  (P.map fun b => b.term.exits).toArray

/-- Region table built from `IR.CFG.regions`, falling back to the trivial closed region
`(fun _ => true, none)` when `bb` is out of range or `IR.CFG.closedB` fails. -/
def progRg {K : Type} (P : TaintNIFull.Prog K) : Nat → (Nat → Bool) × Option Nat :=
  let rs := IR.CFG.regions (progGraph P) (progExits P)
  fun bb =>
    match rs[bb]? with
    | some (r, J) =>
      let inR := fun x => r[x]?.getD false
      if IR.CFG.closedB P.length P.succ P.exits bb inR J then (inR, J)
      else (fun _ => true, none)
    | none => (fun _ => true, none)

/-- Static tables combining `progRg P` with a root table restricted to defined registers. -/
def tabsOf {K : Type} (P : TaintNIFull.Prog K) (rt : Nat → Option (List Nat)) : TaintNIFull.Tabs where
  rg := progRg P
  rt := fun r => if P.defs.contains r then rt r else none

/-- Every region returned by `progRg` (backed by `IR.CFG.regions`) is closed. -/
theorem regions_ok {K : Type} (P : TaintNIFull.Prog K) (rt : Nat → Option (List Nat)) :
    TaintNIFull.RegionsOK P (tabsOf P rt) := by
  intro bb
  have hge : ∀ x, P.length ≤ x → P.succ x = [] ∧ P.exits x = false := fun x hx => by
    simp [TaintNIFull.Prog.succ, TaintNIFull.Prog.exits, List.getElem?_eq_none hx]
  simp only [tabsOf, progRg]
  split
  · next r J _ =>
    split
    · next hc => exact (IR.CFG.closedB_iff hge).1 hc
    · exact IR.CFG.trivial_closed P.succ P.exits bb
  · exact IR.CFG.trivial_closed P.succ P.exits bb

/-! ## `rootsOKB` and `rootsOKB_iff`: decidable root-table verification -/

/-- Decidable check that `rt` is a sound root table (`TaintNIFull.RootsOK`) for `P` under `S`. -/
def rootsOKB {V B K F : Type} (S : TaintNIFull.Sem V B K F) (P : TaintNIFull.Prog K)
    (rt : Nat → Option (List Nat)) : Bool :=
  let defs := P.defs
  let T := tabsOf P rt
  let ro := TaintNIFull.rootsOf P T
  let baseOK := defs.all fun r => match rt r with
    | none => true
    | some Rs => Rs.all fun x => !defs.contains x
  let opOK := P.all fun bk => bk.body.all fun
    | .op d k args => match ro d with
      | none => true
      | some Rs => match S.prov k with
        | none => false
        | some is => is.all fun j => match args[j]? with
          | none => false
          | some a => match ro a with
            | none => false
            | some Ra => Ra.all fun x => Rs.contains x
    | _ => true
  let loadOK := P.all fun bk => bk.body.all fun
    | .load d _ _ => (ro d).isNone
    | _ => true
  let phiOK := P.all fun bk => bk.phis.all fun (d, inc) => match ro d with
    | none => true
    | some Rs => inc.all fun e => match ro e.2 with
      | none => false
      | some Ra => Ra.all fun x => Rs.contains x
  baseOK && opOK && loadOK && phiOK

theorem rootsOKB_iff {V B K F : Type} (S : TaintNIFull.Sem V B K F) (P : TaintNIFull.Prog K)
    (rt : Nat → Option (List Nat)) :
    rootsOKB S P rt = true ↔ TaintNIFull.RootsOK S P (tabsOf P rt) := by
  unfold rootsOKB
  simp only [Bool.and_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨⟨⟨hbase, hop⟩, hload⟩, hphi⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro r Rs hrt x hx
      simp only [tabsOf] at hrt
      split at hrt
      · next hmem =>
        have hdef : r ∈ P.defs := by simpa [List.contains_eq_mem] using hmem
        have hb := hbase r hdef
        rw [hrt] at hb
        have hx' := (List.all_eq_true.1 hb) x hx
        simpa [List.contains_eq_mem] using hx'
      · cases hrt
    · intro b bk i d k args Rs hB hI hRs
      have h1 := hop bk (List.mem_of_getElem? hB) (.op d k args) (List.mem_of_getElem? hI)
      simp only [hRs] at h1
      cases hp : S.prov k with
      | none => simp [hp] at h1
      | some is =>
        rw [hp] at h1
        refine ⟨is, rfl, fun j hj => ?_⟩
        have h2 := (List.all_eq_true.1 h1) j hj
        cases ha : args[j]? with
        | none => simp [ha] at h2
        | some a =>
          rw [ha] at h2; dsimp only at h2
          cases hRa : TaintNIFull.rootsOf P (tabsOf P rt) a with
          | none => simp [hRa] at h2
          | some Ra =>
            rw [hRa] at h2; dsimp only at h2
            refine ⟨a, Ra, rfl, hRa, fun x hx => ?_⟩
            have := (List.all_eq_true.1 h2) x hx
            simpa [List.contains_eq_mem] using this
    · intro b bk i d a n hB hI
      have h1 := hload bk (List.mem_of_getElem? hB) (.load d a n) (List.mem_of_getElem? hI)
      simpa [Option.isNone_iff_eq_none] using h1
    · intro b bk d inc Rs hB hp hRs e he
      have h1 := hphi bk (List.mem_of_getElem? hB) (d, inc) hp
      simp only [hRs] at h1
      have h2 := (List.all_eq_true.1 h1) e he
      cases hRa : TaintNIFull.rootsOf P (tabsOf P rt) e.2 with
      | none => simp [hRa] at h2
      | some Ra =>
        rw [hRa] at h2
        refine ⟨Ra, rfl, fun x hx => ?_⟩
        have := (List.all_eq_true.1 h2) x hx
        simpa [List.contains_eq_mem] using this
  · intro hR
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · intro r hr
      cases hrt : rt r with
      | none => rfl
      | some Rs =>
        rw [List.all_eq_true]
        intro x hx
        have htr : (tabsOf P rt).rt r = some Rs := by
          simp [tabsOf, List.contains_eq_mem, hr, hrt]
        have := hR.base r Rs htr x hx
        simpa [List.contains_eq_mem] using this
    · intro bk hbk ins hins
      cases ins with
      | op d k args =>
        dsimp only
        cases hRs : TaintNIFull.rootsOf P (tabsOf P rt) d with
        | none => rfl
        | some Rs =>
          dsimp only
          obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hbk
          obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hins
          obtain ⟨is, hp, hargs⟩ := hR.op b P[b] i d k args Rs (List.getElem?_eq_getElem hb)
            (by rw [List.getElem?_eq_getElem hi, heq]) hRs
          rw [hp]; dsimp only; rw [List.all_eq_true]
          intro j hj
          obtain ⟨a, Ra, ha, hRa, hsub⟩ := hargs j hj
          rw [ha]; dsimp only; rw [hRa]; dsimp only; rw [List.all_eq_true]
          intro x hx
          simpa [List.contains_eq_mem] using hsub x hx
      | _ => rfl
    · intro bk hbk ins hins
      cases ins with
      | load d a n =>
        obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hbk
        obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hins
        have := hR.load b P[b] i d a n (List.getElem?_eq_getElem hb)
          (by rw [List.getElem?_eq_getElem hi, heq])
        simp [this]
      | _ => rfl
    · intro bk hbk phi hphi
      obtain ⟨d, inc⟩ := phi
      cases hRs : TaintNIFull.rootsOf P (tabsOf P rt) d with
      | none => rfl
      | some Rs =>
        obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hbk
        rw [List.all_eq_true]
        intro e he
        obtain ⟨Ra, hRa, hsub⟩ := hR.phi b P[b] d inc Rs (List.getElem?_eq_getElem hb) hphi hRs e he
        rw [hRa, List.all_eq_true]
        intro x hx
        simpa [List.contains_eq_mem] using hsub x hx

/-! ## Concrete evaluator simulation (`eval_step_sim` and `eval_run_reach`) -/

/-- Allocation size table extracted from a private memory `pm`: live allocations report their byte
size; dead or absent allocations report `-1` so `TaintNIFull.Sem.access` rejects them. -/
def privSizes (pm : Concrete.Priv) (α : Nat) : Int :=
  if pm.base ≤ α ∧ α < pm.base + pm.mem.allocs.size then
    let a := pm.mem.allocs[α - pm.base]!
    if a.live then (a.size : Int) else -1
  else -1

/-- Concrete oracle supplying `Concrete.ops`'s deterministic value whenever `evalSem` leaves an
op undetermined (approximate ops, `freeze` of poison/undef, undef operands). -/
def evalOrc (L : Layout) (ftz : Bool) (ctx : ThreadCtx) (P : TaintNIFull.Prog EvalOp)
    (b i : Nat) (vs : List Val) : Val :=
  match P[b]? >>= fun bk => bk.body[i]? with
  | some (.op _ k _) => (evalOpDet L ftz ctx k vs).toOption.getD Eval.unset
  | _ => Eval.unset

/-- Memory shape agreement with the initial private memory `pm0` (preserved by stores). -/
def MemShape (pm0 pm : Concrete.Priv) : Prop :=
  firstId ≤ pm0.base ∧ pm.base = pm0.base ∧ pm.mem.allocs.size = pm0.mem.allocs.size ∧
  ∀ (k : Nat), (pm.mem.allocs[k]?).map (fun (a : Alloc) => (a.size, a.live)) =
    (pm0.mem.allocs[k]?).map (fun (a : Alloc) => (a.size, a.live))

/-- State simulation between `Eval`'s `(regs, pm)` and `TaintNIFull.St Val (UInt8 × UInt8)`. -/
structure SimState (pm0 : Concrete.Priv) (nregs tmp : Nat) (consts : Nat → Option Val)
    (regs : Array Val) (pm : Concrete.Priv) (s : TaintNIFull.St Val (UInt8 × UInt8)) : Prop where
  regs_size : regs.size = nregs
  tmp_ge : nregs ≤ tmp
  consts_disj : ∀ r v, consts r = some v → nregs ≤ r ∧ r ≠ tmp
  reg_eq : ∀ r < nregs, s.reg r = regs.getD r Eval.unset
  const_eq : ∀ r v, consts r = some v → s.reg r = v
  shape : MemShape pm0 pm
  mem_eq : ∀ k (hk : k < pm.mem.allocs.size) (o : Nat), o < pm.mem.allocs[k].size →
    s.mem (pm.base + k) o = (pm.mem.allocs[k].data.get! o, pm.mem.allocs[k].state.get! o)

/-- Operand correspondence between `Eval.Opnd` and a register index of `TaintNIFull`. -/
def OpndReg (nregs : Nat) (consts : Nat → Option Val) (o : Eval.Opnd) (r : Nat) : Prop :=
  match o with
  | .reg i => r = i ∧ i < nregs
  | .const v => consts r = some v

/-- Edge phi-move correspondence between `Eval.Edge.moves` and `TaintNIFull.moves`. -/
def MovesMatch (nregs : Nat) (consts : Nat → Option Val) :
    List (Nat × Eval.Opnd) → List (Nat × Nat) → Prop
  | [], [] => True
  | (d, o) :: es, (d', r) :: ms => d = d' ∧ d < nregs ∧ OpndReg nregs consts o r ∧ MovesMatch nregs consts es ms
  | _, _ => False

/-- Jump target correspondence between an `Eval.Edge` and block `t` of `P` from block `b`. -/
def EdgeMatch (P : TaintNIFull.Prog EvalOp) (loc : Nat → Nat × Nat) (nregs : Nat)
    (consts : Nat → Option Val) (b : Nat) (e : Eval.Edge) (t : Nat) : Prop :=
  loc e.pc = (t, 0) ∧
  ∃ X ms, P[t]? = some X ∧ TaintNIFull.moves b X.phis = some ms ∧ MovesMatch nregs consts e.moves ms

/-- Instruction-level correspondence between one `Eval.PI` at `pc` and one or two instructions
of `P` at `loc pc = (b, i)` (for the single-function, no-call, no-alloca, no-sync fragment). -/
def InstrSim (L : Layout) (P : TaintNIFull.Prog EvalOp) (loc : Nat → Nat × Nat)
    (nregs tmp : Nat) (consts : Nat → Option Val) (pc : Nat) (ins : Eval.PI) : Prop :=
  let (b, i) := loc pc
  let ap := ins.note &&& Eval.noteApprox != 0
  ∃ bk, P[b]? = some bk ∧
  match ins.op with
  | .ibin op fl lane x y =>
    ins.dst < nregs ∧ loc (pc + 1) = (b, i + 1) ∧
    ∃ rx ry, OpndReg nregs consts x rx ∧ OpndReg nregs consts y ry ∧
      bk.body[i]? = some (.op ins.dst (.ibin op fl lane ap) [rx, ry])
  | .fbin op fl fk x y =>
    ins.dst < nregs ∧ loc (pc + 1) = (b, i + 1) ∧
    ∃ rx ry, OpndReg nregs consts x rx ∧ OpndReg nregs consts y ry ∧
      bk.body[i]? = some (.op ins.dst (.fbin op fl fk ap) [rx, ry])
  | .fneg fl fk x =>
    ins.dst < nregs ∧ loc (pc + 1) = (b, i + 1) ∧
    ∃ rx, OpndReg nregs consts x rx ∧
      bk.body[i]? = some (.op ins.dst (.fneg fl fk ap) [rx])
  | .icmp pr lane x y =>
    ins.dst < nregs ∧ loc (pc + 1) = (b, i + 1) ∧
    ∃ rx ry, OpndReg nregs consts x rx ∧ OpndReg nregs consts y ry ∧
      bk.body[i]? = some (.op ins.dst (.icmp pr lane ap) [rx, ry])
  | .fcmp pr fl fk x y =>
    ins.dst < nregs ∧ loc (pc + 1) = (b, i + 1) ∧
    ∃ rx ry, OpndReg nregs consts x rx ∧ OpndReg nregs consts y ry ∧
      bk.body[i]? = some (.op ins.dst (.fcmp pr fl fk ap) [rx, ry])
  | .freeze x =>
    ins.dst < nregs ∧ loc (pc + 1) = (b, i + 1) ∧
    ∃ rx, OpndReg nregs consts x rx ∧
      bk.body[i]? = some (.op ins.dst (.freeze ap) [rx])
  | .select c t e pz =>
    ins.dst < nregs ∧ loc (pc + 1) = (b, i + 1) ∧
    ∃ rc rt re, OpndReg nregs consts c rc ∧ OpndReg nregs consts t rt ∧ OpndReg nregs consts e re ∧
      bk.body[i]? = some (.op ins.dst (.select pz ap) [rc, rt, re])
  | .cast op fl src dst x pz =>
    ins.dst < nregs ∧ loc (pc + 1) = (b, i + 1) ∧
    ∃ rx, OpndReg nregs consts x rx ∧
      bk.body[i]? = some (.op ins.dst (.cast op fl src dst pz ap) [rx])
  | .gep srcTy fl base idx pz =>
    ins.dst < nregs ∧ loc (pc + 1) = (b, i + 1) ∧
    ∃ rb ris, OpndReg nregs consts base rb ∧ ∃ (hlen : ris.length = idx.size),
      (∀ k (hk : k < idx.size), OpndReg nregs consts idx[k] (ris[k]'(hlen ▸ hk))) ∧
      bk.body[i]? = some (.op ins.dst (.gep srcTy fl pz ap) (rb :: ris))
  | .extractelement v ix pz =>
    ins.dst < nregs ∧ loc (pc + 1) = (b, i + 1) ∧
    ∃ rv rix, OpndReg nregs consts v rv ∧ OpndReg nregs consts ix rix ∧
      bk.body[i]? = some (.op ins.dst (.extractelement pz ap) [rv, rix])
  | .insertelement v e ix pz =>
    ins.dst < nregs ∧ loc (pc + 1) = (b, i + 1) ∧
    ∃ rv re rix, OpndReg nregs consts v rv ∧ OpndReg nregs consts e re ∧ OpndReg nregs consts ix rix ∧
      bk.body[i]? = some (.op ins.dst (.insertelement pz ap) [rv, re, rix])
  | .shufflevector x y mask ud =>
    ins.dst < nregs ∧ loc (pc + 1) = (b, i + 1) ∧
    ∃ rx ry, OpndReg nregs consts x rx ∧ OpndReg nregs consts y ry ∧
      bk.body[i]? = some (.op ins.dst (.shufflevector mask ud ap) [rx, ry])
  | .extractvalue x idx =>
    ins.dst < nregs ∧ loc (pc + 1) = (b, i + 1) ∧
    ∃ rx, OpndReg nregs consts x rx ∧
      bk.body[i]? = some (.op ins.dst (.extractvalue idx ap) [rx])
  | .insertvalue x e idx =>
    ins.dst < nregs ∧ loc (pc + 1) = (b, i + 1) ∧
    ∃ rx re, OpndReg nregs consts x rx ∧ OpndReg nregs consts e re ∧
      bk.body[i]? = some (.op ins.dst (.insertvalue idx ap) [rx, re])
  | .load ty a _ =>
    ins.dst < nregs ∧ loc (pc + 1) = (b, i + 2) ∧
    ∃ ra info, OpndReg nregs consts a ra ∧ L.info ty = .ok info ∧
      FitsRead L layoutFuel ty info.size ∧
      bk.body[i]? = some (.load tmp ra info.size) ∧
      bk.body[i + 1]? = some (.op ins.dst (.decode ty info.size) [tmp])
  | .store ty v a _ =>
    loc (pc + 1) = (b, i + 2) ∧
    ∃ rv ra info, OpndReg nregs consts v rv ∧ OpndReg nregs consts a ra ∧ L.info ty = .ok info ∧
      bk.body[i]? = some (.op tmp (.encode ty info.size) [rv]) ∧
      bk.body[i + 1]? = some (.store ra tmp info.size)
  | .br e =>
    bk.body[i]? = none ∧ ∃ t, bk.term = .br t ∧ EdgeMatch P loc nregs consts b e t
  | .condbr c te fe =>
    bk.body[i]? = none ∧ ∃ rc tt tf, OpndReg nregs consts c rc ∧
      bk.term = .cond rc .condbr [tt, tf] ∧
      EdgeMatch P loc nregs consts b te tt ∧ EdgeMatch P loc nregs consts b fe tf
  | .switch c dflt cases =>
    bk.body[i]? = none ∧ ∃ rc td ts, OpndReg nregs consts c rc ∧
      bk.term = .cond rc (.switch (cases.toList.map Prod.fst)) (td :: ts) ∧
      EdgeMatch P loc nregs consts b dflt td ∧
      ∃ (hlen : ts.length = cases.size),
        ∀ k (hk : k < cases.size), EdgeMatch P loc nregs consts b cases[k].2 (ts[k]'(hlen ▸ hk))
  | .ret _ => bk.body[i]? = none ∧ bk.term = .ret
  | .fault f =>
    (f = .unreachable ∧ bk.body[i]? = none ∧ bk.term = .unreachable) ∨
    (∃ d, bk.body[i]? = some (.op d (.fault f) []))
  | .alloca .. | .call .. | .ext .. | .sync .. | .atomicrmw .. | .cmpxchg .. | .fence .. => False

/-- Program-level correspondence for function `fi` of `p` (`p.yieldShared = false`). -/
structure ProgSim (L : Layout) (p : Eval.Prog) (fi : Nat) (f : Eval.PFn)
    (P : TaintNIFull.Prog EvalOp) (loc : Nat → Nat × Nat) (tmp : Nat)
    (consts : Nat → Option Val) : Prop where
  yieldShared_false : p.yieldShared = false
  fn_eq : p.fns[fi]? = some f
  instrs : ∀ pc, InstrSim L P loc f.nregs tmp consts pc (f.code.getD pc default)

/-- Configuration correspondence between a single-function `Eval.Thread` + `Priv` and a
`TaintNIFull.Cf`. -/
structure SimCfg (pm0 : Concrete.Priv) (fi nregs tmp : Nat) (loc : Nat → Nat × Nat)
    (consts : Nat → Option Val) (t : Eval.Thread) (pm : Concrete.Priv)
    (c : TaintNIFull.Cf Val (UInt8 × UInt8)) : Prop where
  fn_eq : t.fn = fi
  stack_nil : t.stack = []
  allocs_nil : t.allocs = []
  loc_eq : loc t.pc = (c.b, c.i)
  state : SimState pm0 nregs tmp consts t.regs pm c.s

/-- Scalar division by zero has a well-typed non-poison dividend (where `Eval.ibinLane` agrees
with `Int.V.binop` and LLVM 14 LangRef). -/
def DivTyped (op : Eval.POp) (regs : Array Val) : Prop :=
  match op with
  | .ibin bop _ _ a b =>
    Eval.isDiv bop = true →
    ∀ w, Eval.fetch regs b = .int w 0 → Concrete.okW w = true →
      (∃ x, Eval.fetch regs a = .int w x) ∨ Eval.fetch regs a = .undef (.int w)
  | _ => True

/-- A return value (if any) is defined (always holds for `ret void`). -/
def RetDefined (op : Eval.POp) (regs : Array Val) : Prop :=
  match op with
  | .ret (some v) => Eval.isUnset (Eval.fetch regs v) = false
  | _ => True

/-- Per-step side condition on the current instruction. -/
def StepOK (p : Eval.Prog) (t : Eval.Thread) : Prop :=
  let ins := (p.fns.getD t.fn default).code.getD t.pc default
  DivTyped ins.op t.regs ∧ RetDefined ins.op t.regs

/-- `StepOK` holds at every step taken during `Eval.run` up to budget `n`. -/
def RunOK (L : Layout) (ftz : Bool) (p : Eval.Prog) : Nat → Eval.Thread → Concrete.Priv → Prop
  | 0, _, _ => True
  | n + 1, t, pm =>
    StepOK p t ∧
    match Eval.step (Concrete.ops L ftz) p (fun _ _ _ _ => ()) t pm () with
    | .next t' pm' () => RunOK L ftz p n t' pm'
    | .stop .. => True

/-- One or two steps of `TaintNIFull.step` reaching configuration `c'`. -/
def Step12 {V B K F : Type} (S : TaintNIFull.Sem V B K F) (P : TaintNIFull.Prog K)
    (orc : Nat → Nat → List V → V) (c c' : TaintNIFull.Cf V B) : Prop :=
  TaintNIFull.step S P orc c = .next c' ∨
  ∃ c₁, TaintNIFull.step S P orc c = .next c₁ ∧ TaintNIFull.step S P orc c₁ = .next c'

/-- Fault reached in one or two steps of `TaintNIFull.step`. -/
def Fault12 {V B K F : Type} (S : TaintNIFull.Sem V B K F) (P : TaintNIFull.Prog K)
    (orc : Nat → Nat → List V → V) (c : TaintNIFull.Cf V B) : Prop :=
  (∃ b i f, TaintNIFull.step S P orc c = .fault b i f) ∨
  ∃ c₁ b i f, TaintNIFull.step S P orc c = .next c₁ ∧ TaintNIFull.step S P orc c₁ = .fault b i f

theorem step12_reach {V B K F : Type} {S : TaintNIFull.Sem V B K F} {P : TaintNIFull.Prog K}
    {orc : Nat → Nat → List V → V} {c c' : TaintNIFull.Cf V B} {r : TaintNIFull.Res V B F}
    (h12 : Step12 S P orc c c') (hr : TaintNIFull.Reach S P orc c' r) :
    TaintNIFull.Reach S P orc c r := by
  rcases h12 with h | ⟨c₁, h1, h2⟩
  · exact .next h hr
  · exact .next h1 (.next h2 hr)

theorem fault12_reach {V B K F : Type} {S : TaintNIFull.Sem V B K F} {P : TaintNIFull.Prog K}
    {orc : Nat → Nat → List V → V} {c : TaintNIFull.Cf V B} (hf : Fault12 S P orc c) :
    ∃ b i f, TaintNIFull.Reach S P orc c (.fault b i f) := by
  rcases hf with ⟨b, i, f, h⟩ | ⟨c₁, b, i, f, h1, h2⟩
  · exact ⟨b, i, f, .fault h⟩
  · exact ⟨b, i, f, .next h1 (.fault h2)⟩

/-! ### Helper lemmas for simulation -/

private theorem simState_opnd {pm0 : Concrete.Priv} {nregs tmp : Nat} {consts : Nat → Option Val}
    {regs : Array Val} {pm : Concrete.Priv} {s : TaintNIFull.St Val (UInt8 × UInt8)}
    (hs : SimState pm0 nregs tmp consts regs pm s) {o : Eval.Opnd} {r : Nat}
    (ho : OpndReg nregs consts o r) : s.reg r = Eval.fetch regs o := by
  cases o with
  | reg i =>
    obtain ⟨rfl, hi⟩ := ho
    exact hs.reg_eq r hi
  | const v => exact hs.const_eq r v ho

private theorem simState_setReg {pm0 : Concrete.Priv} {nregs tmp : Nat} {consts : Nat → Option Val}
    {regs : Array Val} {pm : Concrete.Priv} {s : TaintNIFull.St Val (UInt8 × UInt8)}
    (hs : SimState pm0 nregs tmp consts regs pm s) {d : Nat} (hd : d < nregs) (v : Val) :
    SimState pm0 nregs tmp consts (regs.setIfInBounds d v) pm (s.setReg d v) where
  regs_size := by simp [hs.regs_size]
  tmp_ge := hs.tmp_ge
  consts_disj := hs.consts_disj
  reg_eq := fun r hr => by
    simp only [TaintNIFull.St.setReg, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds,
      hs.regs_size]
    by_cases hrd : r = d
    · subst hrd; simp [hd]
    · have hdr : d ≠ r := Ne.symm hrd
      simp only [hrd, ite_false, hdr]
      simpa [Array.getD_eq_getD_getElem?] using hs.reg_eq r hr
  const_eq := fun r c hc => by
    have hge := (hs.consts_disj r c hc).1
    have hne : r ≠ d := by omega
    simp [TaintNIFull.St.setReg, hne, hs.const_eq r c hc]
  shape := hs.shape
  mem_eq := hs.mem_eq

private theorem simState_setTmp {pm0 : Concrete.Priv} {nregs tmp : Nat} {consts : Nat → Option Val}
    {regs : Array Val} {pm : Concrete.Priv} {s : TaintNIFull.St Val (UInt8 × UInt8)}
    (hs : SimState pm0 nregs tmp consts regs pm s) (v : Val) :
    SimState pm0 nregs tmp consts regs pm (s.setReg tmp v) where
  regs_size := hs.regs_size
  tmp_ge := hs.tmp_ge
  consts_disj := hs.consts_disj
  reg_eq := fun r hr => by
    have hne : r ≠ tmp := by have := hs.tmp_ge; omega
    simp [TaintNIFull.St.setReg, hne, hs.reg_eq r hr]
  const_eq := fun r c hc => by
    have hne := (hs.consts_disj r c hc).2
    simp [TaintNIFull.St.setReg, hne, hs.const_eq r c hc]
  shape := hs.shape
  mem_eq := hs.mem_eq

private theorem simState_writeAll {pm0 : Concrete.Priv} {nregs tmp : Nat} {consts : Nat → Option Val}
    {regs0 : Array Val} {pm : Concrete.Priv} {s0 : TaintNIFull.St Val (UInt8 × UInt8)}
    (hs0 : SimState pm0 nregs tmp consts regs0 pm s0) :
    ∀ {es : List (Nat × Eval.Opnd)} {ms : List (Nat × Nat)}
      {regs : Array Val} {s : TaintNIFull.St Val (UInt8 × UInt8)},
      SimState pm0 nregs tmp consts regs pm s →
      MovesMatch nregs consts es ms →
      SimState pm0 nregs tmp consts
        (Eval.writeAll regs (es.map fun ds => (ds.1, Eval.fetch regs0 ds.2))) pm
        (s.setRegs (ms.map fun m => (m.1, s0.reg m.2)))
  | [], [], _, _, hs, _ => hs
  | (d, o) :: es, (d', r) :: ms, regs, s, hs, ⟨hd, hlt, ho, hrest⟩ => by
    subst hd
    simp only [List.map_cons, Eval.writeAll, List.foldl_cons, TaintNIFull.St.setRegs]
    rw [simState_opnd hs0 ho]
    exact simState_writeAll hs0 (simState_setReg hs hlt _) hrest

private theorem simState_applyMoves {pm0 : Concrete.Priv} {nregs tmp : Nat} {consts : Nat → Option Val}
    {regs : Array Val} {pm : Concrete.Priv} {s : TaintNIFull.St Val (UInt8 × UInt8)}
    (hs : SimState pm0 nregs tmp consts regs pm s)
    {es : List (Nat × Eval.Opnd)} {ms : List (Nat × Nat)}
    (hm : MovesMatch nregs consts es ms) :
    SimState pm0 nregs tmp consts (Eval.applyMoves regs es) pm
      (s.setRegs (ms.map fun m => (m.1, s.reg m.2))) := by
  rw [Eval.applyMoves_eq]
  exact simState_writeAll hs hs hm

private theorem memShape_privSizes {pm0 pm : Concrete.Priv} (h : MemShape pm0 pm) :
    privSizes pm = privSizes pm0 := by
  funext α
  obtain ⟨_, hbase, hsz, hall⟩ := h
  unfold privSizes
  rw [hbase, hsz]
  by_cases hc : pm0.base ≤ α ∧ α < pm0.base + pm0.mem.allocs.size
  · simp only [hc]
    have hlt : α - pm0.base < pm0.mem.allocs.size := by omega
    have hlt' : α - pm0.base < pm.mem.allocs.size := by omega
    have hk := hall (α - pm0.base)
    rw [Array.getElem?_eq_getElem hlt', Array.getElem?_eq_getElem hlt] at hk
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hk
    have h1 : pm.mem.allocs[α - pm0.base]! = pm.mem.allocs[α - pm0.base]'hlt' := by
      simp [hlt']
    have h2 : pm0.mem.allocs[α - pm0.base]! = pm0.mem.allocs[α - pm0.base]'hlt := by
      simp [hlt]
    rw [h1, h2, hk.1, hk.2]
  · simp only [hc, ite_false]

private theorem priv_access_iff {L : Layout} {ftz : Bool} {ctx : ThreadCtx} {pm0 pm : Concrete.Priv}
    (hsh : MemShape pm0 pm) (v : Val) (n : Nat) (w : Bool) :
    (∃ as p q k o, Eval.address v = .ok (.ptr as p) ∧ pm.loc p = .ok q ∧
        pm.mem.access q n w = .ok (k, o)) ↔
    ((evalSem L ftz ctx (privSizes pm0)).access v n).isSome = true := by
  rw [← memShape_privSizes hsh]
  obtain ⟨hfirst, hbase, _, _⟩ := hsh
  have hfirst' : firstId ≤ pm.base := hbase ▸ hfirst
  constructor
  · rintro ⟨as, p, q, k, o, haddr, hloc, hacc⟩
    cases v with
    | ptr as' p' =>
      simp only [Eval.address, pure, Except.pure, Except.ok.injEq, Val.ptr.injEq] at haddr
      obtain ⟨rfl, rfl⟩ := haddr
      obtain ⟨a, ha, hlive, hoff0, hoffn, hk, ho⟩ := access_ok hacc
      unfold Concrete.Priv.loc at hloc
      split at hloc
      · next hlt =>
        simp only [pure, Except.pure, Except.ok.injEq] at hloc; subst hloc
        have := (get?_some ha).1; omega
      · split at hloc
        · next hrange =>
          simp only [pure, Except.pure, Except.ok.injEq] at hloc; subst hloc
          have hp0 : p'.alloc ≠ 0 := by simp [firstId] at hfirst'; omega
          have hidx : p'.alloc - pm.base < pm.mem.allocs.size := by omega
          have hga : pm.mem.allocs[p'.alloc - pm.base]? = some a := by
            have := (get?_some ha).2
            simpa [Nat.add_sub_cancel] using this
          have hget : pm.mem.allocs[p'.alloc - pm.base]! = a :=
            getElem!_of_getElem? hga
          simp only [TaintNIFull.Sem.access, evalSem, evalAddr, hp0, ite_false, privSizes,
            hrange, ite_true, hget, hlive, hoff0, hoffn, and_self, Option.isSome_some]
        · simp [Concrete.unsup] at hloc
    | poison t =>
      simp [Eval.address, Eval.isUnset, throw, throwThe, MonadExceptOf.throw] at haddr
    | undef t =>
      cases hu : Eval.isUnset (.undef t) <;>
        simp [Eval.address, hu, throw, throwThe, MonadExceptOf.throw] at haddr
    | _ => simp [Eval.address] at haddr
  · intro hacc
    cases v with
    | ptr as p =>
      simp only [TaintNIFull.Sem.access, evalSem, evalAddr] at hacc
      by_cases hp0 : p.alloc = 0
      · simp [hp0] at hacc
      · simp only [hp0, ite_false] at hacc
        by_cases hbounds : 0 ≤ p.off ∧ p.off + n ≤ privSizes pm p.alloc
        · obtain ⟨ho0, hon⟩ := hbounds
          unfold privSizes at hon
          by_cases hrange : pm.base ≤ p.alloc ∧ p.alloc < pm.base + pm.mem.allocs.size
          · rw [ite_eq_left hrange] at hon
            have hidx : p.alloc - pm.base < pm.mem.allocs.size := by omega
            have hget : pm.mem.allocs[p.alloc - pm.base]! = pm.mem.allocs[p.alloc - pm.base]'hidx := by
              simp [hidx]
            dsimp only at hon
            rw [hget] at hon
            cases hlive : (pm.mem.allocs[p.alloc - pm.base]'hidx).live with
            | false => rw [hlive] at hon; simp at hon; omega
            | true =>
              simp only [hlive, ite_true] at hon
              have hnotlt : ¬ (p.alloc < firstId) := by omega
              have hloc : pm.loc p = .ok ⟨p.alloc - pm.base + firstId, p.off⟩ := by
                simp [Concrete.Priv.loc, hnotlt, hrange, pure, Except.pure]
              have hgetm : pm.mem.get? (p.alloc - pm.base + firstId) = some (pm.mem.allocs[p.alloc - pm.base]'hidx) := by
                unfold Mem.get?
                rw [ite_eq_right (by omega), Nat.add_sub_cancel, Array.getElem?_eq_getElem hidx]
              have hlt' : 0 ≤ p.off ∧ p.off + n ≤ (pm.mem.allocs[p.alloc - pm.base]'hidx).size := ⟨ho0, hon⟩
              have hmacc : pm.mem.access ⟨p.alloc - pm.base + firstId, p.off⟩ n w =
                  .ok (p.alloc - pm.base, p.off.toNat) := by
                rw [access_live pm.mem ⟨p.alloc - pm.base + firstId, p.off⟩ n w
                  (pm.mem.allocs[p.alloc - pm.base]'hidx) hgetm hlive]
                simp only [hlt', and_self, ite_true, Nat.add_sub_cancel]
              exact ⟨as, p, _, p.alloc - pm.base, p.off.toNat, rfl, hloc, hmacc⟩
          · rw [ite_eq_right hrange] at hon; omega
        · simp [hbounds] at hacc
    | _ => simp [TaintNIFull.Sem.access, evalSem, evalAddr] at hacc

private theorem rd_length {V B : Type} (s : TaintNIFull.St V B) (α : Nat) (o : Int) (n : Nat) :
    (s.rd α o n).length = n := by
  induction n generalizing o with
  | zero => rfl
  | succ n ih => simp [TaintNIFull.St.rd, ih]

private theorem rd_getElem {V B : Type} (s : TaintNIFull.St V B) (α : Nat) (o : Int) :
    ∀ (n j : Nat) (hj : j < (s.rd α o n).length),
      (s.rd α o n)[j]'hj = s.mem α (o + j)
  | 0, _, hj => by simp [TaintNIFull.St.rd] at hj
  | n + 1, 0, _ => by simp [TaintNIFull.St.rd]
  | n + 1, j + 1, hj => by
    simp only [TaintNIFull.St.rd, List.getElem_cons_succ]
    rw [rd_getElem s α (o + 1) n j (by simpa [TaintNIFull.St.rd] using hj)]
    congr 1; omega

private theorem wr_get {V B : Type} (s : TaintNIFull.St V B) (α : Nat) (β : Nat) (p : Int) :
    ∀ (bs : List B) (o : Int),
      (s.wr α o bs).mem β p =
        if h : β = α ∧ o ≤ p ∧ p < o + bs.length then bs[(p - o).toNat]'(by omega)
        else s.mem β p
  | [], o => by simp [TaintNIFull.St.wr]; omega
  | x :: bs, o => by
    simp only [TaintNIFull.St.wr, wr_get _ α β p bs (o + 1), List.length_cons]
    split
    · next htail =>
      split
      · have hidx : (p - o).toNat = (p - (o + 1)).toNat + 1 := by omega
        simp [hidx]
      · omega
    · next htail =>
      simp only [TaintNIFull.St.setMem]
      split
      · next hhead =>
        split
        · have hidx : (p - o).toNat = 0 := by omega
          simp [hidx]
        · omega
      · next hhead =>
        split
        · omega
        · rfl

private theorem switch_edgeMatch {P : TaintNIFull.Prog EvalOp} {loc : Nat → Nat × Nat}
    {nregs : Nat} {consts : Nat → Option Val} {bb : Nat} {dflt : Eval.Edge} {td : Nat}
    (hd : EdgeMatch P loc nregs consts bb dflt td) :
    ∀ (cases : List (UInt64 × Eval.Edge)) (ts : List Nat) (b : UInt64)
      (hlen : ts.length = cases.length),
      (∀ k (hk : k < cases.length), EdgeMatch P loc nregs consts bb (cases[k]'hk).2 (ts[k]'(hlen ▸ hk))) →
      ∃ t, (td :: ts)[(findValIdx b (cases.map Prod.fst)).elim 0 (· + 1)]? = some t ∧
        EdgeMatch P loc nregs consts bb ((cases.find? (·.1 == b)).elim dflt (·.2)) t
  | [], [], b, _, _ => ⟨td, rfl, hd⟩
  | (k0, e0) :: rest, t0 :: ts', b, hlen, hmatch => by
    simp only [List.map_cons, findValIdx, List.find?_cons]
    by_cases hkb : k0 == b
    · simp only [hkb, ite_true, Option.elim_some, List.getElem?_cons_succ, List.getElem?_cons_zero]
      exact ⟨t0, rfl, hmatch 0 (by simp)⟩
    · simp only [hkb, Bool.false_eq_true, ite_false]
      obtain ⟨t, ht, hem⟩ := switch_edgeMatch hd rest ts' b (by simpa using hlen)
        (fun j hj => hmatch (j + 1) (by simpa using hj))
      refine ⟨t, ?_, hem⟩
      cases hf : findValIdx b (rest.map Prod.fst) with
      | none =>
        simp only [hf, Option.elim_none, List.getElem?_cons_zero] at ht
        simp only [Option.map_none, Option.elim_none, List.getElem?_cons_zero]
        exact ht
      | some j =>
        simp only [hf, Option.elim_some, List.getElem?_cons_succ] at ht
        simp only [Option.map_some, Option.elim_some, List.getElem?_cons_succ]
        exact ht
  | [], _ :: _, _, hlen, _ | _ :: _, [], _, hlen, _ => by simp at hlen

private theorem array_find?_eq_list {α : Type} (xs : Array α) (p : α → Bool) :
    xs.find? p = xs.toList.find? p := Array.find?_toList.symm

private theorem sim_op_step {L : Layout} {ftz : Bool} {pm0 pm : Concrete.Priv} {fi : Nat}
    {f : Eval.PFn} {P : TaintNIFull.Prog EvalOp} {loc : Nat → Nat × Nat} {tmp : Nat}
    {consts : Nat → Option Val} {t : Eval.Thread} {c : TaintNIFull.Cf Val (UInt8 × UInt8)}
    {bk : TaintNIFull.Blk EvalOp} {d : Nat} {k : EvalOp} {args : List Nat}
    (hcfg : SimCfg pm0 fi f.nregs tmp loc consts t pm c)
    (hB : P[c.b]? = some bk) (hI : bk.body[c.i]? = some (.op d k args))
    (hd : d < f.nregs) (hnext : loc (t.pc + 1) = (c.b, c.i + 1)) :
    match evalOpDet L ftz t.ctx k (args.map c.s.reg) with
    | .ok v =>
      ∃ c', TaintNIFull.step (evalSem L ftz t.ctx (privSizes pm0)) P (evalOrc L ftz t.ctx P) c = .next c' ∧
        ∀ notes', SimCfg pm0 fi f.nregs tmp loc consts
          { t with pc := t.pc + 1, regs := t.regs.setIfInBounds d v, steps := t.steps + 1, notes := notes' } pm c'
    | .error flt =>
      TaintNIFull.step (evalSem L ftz t.ctx (privSizes pm0)) P (evalOrc L ftz t.ctx P) c =
        .fault c.b c.i (.prim flt) := by
  cases hdet : evalOpDet L ftz t.ctx k (args.map c.s.reg) with
  | error flt =>
    simp [TaintNIFull.step, evalSem, hB, hI, hdet]
  | ok v =>
    refine ⟨⟨c.b, c.i + 1, c.s.setReg d v⟩, ?_, fun _ => ?_⟩
    · have horc : evalOrc L ftz t.ctx P c.b c.i (args.map c.s.reg) = v := by
        unfold evalOrc
        simp only [hB, bind, Option.bind, hI, hdet, Except.toOption, Option.getD_some]
      simp only [TaintNIFull.step, evalSem, hB, hI, hdet]
      cases isUndet k (args.map c.s.reg) <;> simp [horc]
    · exact {
        fn_eq := hcfg.fn_eq
        stack_nil := hcfg.stack_nil
        allocs_nil := hcfg.allocs_nil
        loc_eq := hnext
        state := simState_setReg hcfg.state hd v
      }

private theorem sim_jump_step {pm0 pm : Concrete.Priv} {fi : Nat}
    {f : Eval.PFn} {P : TaintNIFull.Prog EvalOp} {loc : Nat → Nat × Nat} {tmp : Nat}
    {consts : Nat → Option Val} {t : Eval.Thread} {c : TaintNIFull.Cf Val (UInt8 × UInt8)}
    {e : Eval.Edge} {tgt : Nat}
    (hcfg : SimCfg pm0 fi f.nregs tmp loc consts t pm c)
    (he : EdgeMatch P loc f.nregs consts c.b e tgt) :
    ∃ c', TaintNIFull.jump (F := Fault) P c tgt = .next c' ∧
      SimCfg pm0 fi f.nregs tmp loc consts
        { t with pc := e.pc, regs := Eval.applyMoves t.regs e.moves, steps := t.steps + 1 } pm c' := by
  obtain ⟨hloc, X, ms, hX, hms, hmm⟩ := he
  refine ⟨⟨tgt, 0, c.s.setRegs (ms.map fun m => (m.1, c.s.reg m.2))⟩, ?_, ?_⟩
  · simp [TaintNIFull.jump, hX, hms]
  · exact {
      fn_eq := hcfg.fn_eq
      stack_nil := hcfg.stack_nil
      allocs_nil := hcfg.allocs_nil
      loc_eq := hloc
      state := simState_applyMoves hcfg.state hmm
    }

private theorem sim_put_r {α : Type} {L : Layout} {ftz : Bool} {pm0 pm : Concrete.Priv} {fi : Nat}
    {f : Eval.PFn} {P : TaintNIFull.Prog EvalOp} {loc : Nat → Nat × Nat} {tmp : Nat}
    {consts : Nat → Option Val} {ctx : ThreadCtx} {pc rdst depth steps pend : Nat} {notes : UInt8}
    {regs : Array Val} {c : TaintNIFull.Cf Val (UInt8 × UInt8)}
    {bk : TaintNIFull.Blk EvalOp} {d line : Nat} {insNote n : UInt8} {k : EvalOp} {args : List Nat}
    {hook : Eval.Hook α} {acc : α} {r : R Val}
    (hcfg : SimCfg pm0 fi f.nregs tmp loc consts
      ⟨ctx, fi, pc, regs, [], rdst, [], depth, steps, notes, pend⟩ pm c)
    (hB : P[c.b]? = some bk) (hI : bk.body[c.i]? = some (.op d k args))
    (hd : d < f.nregs) (hnext : loc (pc + 1) = (c.b, c.i + 1))
    (heq : evalOpDet L ftz ctx k (args.map c.s.reg) = r) :
    match (match r with
      | .ok v =>
        let n' := n ||| insNote
        Eval.Out.next ⟨ctx, fi, pc + 1, regs.setIfInBounds d v, [], rdst, [], depth,
          steps + 1, notes ||| n', pend⟩ pm (hook acc line v n')
      | .error flt =>
        Eval.Out.stop (.fault flt line)
          ⟨ctx, fi, pc, regs, [], rdst, [], depth, steps + 1, notes, pend⟩ pm acc) with
    | .next t' pm' _ =>
      t'.ctx = ctx ∧ ∃ c',
        Step12 (evalSem L ftz ctx (privSizes pm0)) P (evalOrc L ftz ctx P) c c' ∧
        SimCfg pm0 fi f.nregs tmp loc consts t' pm' c'
    | .stop (.done _) _ _ _ =>
      TaintNIFull.step (evalSem L ftz ctx (privSizes pm0)) P (evalOrc L ftz ctx P) c = .done
    | .stop (.fault _ _) _ _ _ =>
      Fault12 (evalSem L ftz ctx (privSizes pm0)) P (evalOrc L ftz ctx P) c
    | .stop _ _ _ _ => False := by
  have hsim := sim_op_step (L := L) (ftz := ftz) hcfg hB hI hd hnext
  rw [heq] at hsim
  cases r with
  | error flt => exact .inl ⟨_, _, _, hsim⟩
  | ok v =>
    obtain ⟨c', hst, hcf⟩ := hsim
    exact ⟨rfl, c', .inl hst, hcf _⟩

private theorem ops_ibin (L : Layout) (ftz : Bool) (op : BinOp) (fl : Flags) (l : Ty) (x y : Val) :
    (Concrete.ops L ftz).ibin op fl l x y = Concrete.ibin op fl x y := rfl

private theorem ops_fbin (L : Layout) (ftz : Bool) (op : BinOp) (fl : Flags) (k : FKind) (x y : Val) :
    (Concrete.ops L ftz).fbin op fl k x y = Concrete.fbin ftz op k x y := rfl

private theorem ops_icmp (L : Layout) (ftz : Bool) (p : ICmp) (l : Ty) (x y : Val) :
    (Concrete.ops L ftz).icmp p l x y = Concrete.icmp p x y := rfl

private theorem ops_gep (L : Layout) (ftz : Bool) (src : Ty) (fl : Flags) (b : Val) (idx : Array Val) :
    (Concrete.ops L ftz).gep src fl b idx = Concrete.gep L src b idx := rfl

private theorem address_ok {v u : Val} (h : Eval.address v = .ok u) :
    ∃ as p, v = .ptr as p ∧ u = .ptr as p := by
  cases v with
  | ptr as p =>
    simp only [Eval.address, pure, Except.pure, Except.ok.injEq] at h
    exact ⟨as, p, rfl, h.symm⟩
  | poison t =>
    simp [Eval.address, Eval.isUnset, throw, throwThe, MonadExceptOf.throw] at h
  | undef t =>
    cases hu : Eval.isUnset (.undef t) <;>
      simp [Eval.address, hu, throw, throwThe, MonadExceptOf.throw] at h
  | _ => simp [Eval.address] at h

private theorem sim_load_step {α : Type} {L : Layout} {ftz : Bool} {p : Eval.Prog}
    {hook : Eval.Hook α} {pm0 pm : Concrete.Priv} {fi : Nat} {f : Eval.PFn}
    {P : TaintNIFull.Prog EvalOp} {loc : Nat → Nat × Nat} {tmp : Nat}
    {consts : Nat → Option Val} {ctx : ThreadCtx} {pc rdst depth steps pend : Nat} {notes : UInt8}
    {regs : Array Val} {acc : α} {c : TaintNIFull.Cf Val (UInt8 × UInt8)}
    {bk : TaintNIFull.Blk EvalOp} {ty : Ty} {a : Eval.Opnd} {al : Option Nat}
    {d line : Nat} {insNote : UInt8} {ra : Nat} {info : Info}
    (hcfg : SimCfg pm0 fi f.nregs tmp loc consts
      ⟨ctx, fi, pc, regs, [], rdst, [], depth, steps, notes, pend⟩ pm c)
    (hsh_false : ∀ v, p.shared v = false)
    (hB : P[c.b]? = some bk) (hd : d < f.nregs) (hnext : loc (pc + 1) = (c.b, c.i + 2))
    (hra : OpndReg f.nregs consts a ra) (hinfo : L.info ty = .ok info)
    (hfit : FitsRead L layoutFuel ty info.size)
    (hI1 : bk.body[c.i]? = some (.load tmp ra info.size))
    (hI2 : bk.body[c.i + 1]? = some (.op d (.decode ty info.size) [tmp])) :
    match (match Eval.address (Eval.fetch regs a) with
      | .ok ptr =>
        if p.shared ptr then
          Eval.Out.stop (.load ty ptr al line)
            ⟨ctx, fi, pc + 1, regs, [], rdst, [], depth, steps + 1, notes, d⟩ pm acc
        else
          match (Concrete.ops L ftz).load pm ty ptr al with
          | .ok v =>
            let n' := (0 : UInt8) ||| insNote
            Eval.Out.next ⟨ctx, fi, pc + 1, regs.setIfInBounds d v, [], rdst, [], depth,
              steps + 1, notes ||| n', pend⟩ pm (hook acc line v n')
          | .error flt =>
            Eval.Out.stop (.fault flt line)
              ⟨ctx, fi, pc, regs, [], rdst, [], depth, steps + 1, notes, pend⟩ pm acc
      | .error flt =>
        Eval.Out.stop (.fault flt line)
          ⟨ctx, fi, pc, regs, [], rdst, [], depth, steps + 1, notes, pend⟩ pm acc) with
    | .next t' pm' _ =>
      t'.ctx = ctx ∧ ∃ c',
        Step12 (evalSem L ftz ctx (privSizes pm0)) P (evalOrc L ftz ctx P) c c' ∧
        SimCfg pm0 fi f.nregs tmp loc consts t' pm' c'
    | .stop (.done _) _ _ _ =>
      TaintNIFull.step (evalSem L ftz ctx (privSizes pm0)) P (evalOrc L ftz ctx P) c = .done
    | .stop (.fault _ _) _ _ _ =>
      Fault12 (evalSem L ftz ctx (privSizes pm0)) P (evalOrc L ftz ctx P) c
    | .stop _ _ _ _ => False := by
  have hfa := simState_opnd hcfg.state hra
  have hacc_iff := priv_access_iff (L := L) (ftz := ftz) (ctx := ctx) hcfg.state.shape
    (Eval.fetch regs a) info.size false
  cases haddr : Eval.address (Eval.fetch regs a) with
  | error flt =>
    have hnone : (evalSem L ftz ctx (privSizes pm0)).access (c.s.reg ra) info.size = none := by
      rw [hfa]
      cases ha : (evalSem L ftz ctx (privSizes pm0)).access (Eval.fetch regs a) info.size with
      | none => rfl
      | some _ =>
        obtain ⟨_, _, _, _, _, haddr', _⟩ := hacc_iff.2 (by simp [ha])
        rw [haddr] at haddr'; cases haddr'
    refine .inl ⟨c.b, c.i, .mem (c.s.reg ra) info.size false, ?_⟩
    simp [TaintNIFull.step, hB, hI1, hnone]
  | ok ptr =>
    obtain ⟨as, ptr', hv, rfl⟩ := address_ok haddr
    simp only [hsh_false, Bool.false_eq_true, ite_false, Concrete.ops]
    cases hloc : pm.loc ptr' with
    | error flt =>
      have hnone : (evalSem L ftz ctx (privSizes pm0)).access (c.s.reg ra) info.size = none := by
        rw [hfa]
        cases ha : (evalSem L ftz ctx (privSizes pm0)).access (Eval.fetch regs a) info.size with
        | none => rfl
        | some _ =>
          obtain ⟨_, _, _, _, _, haddr', hloc', _⟩ := hacc_iff.2 (by simp [ha])
          rw [haddr] at haddr'; cases haddr'; rw [hloc] at hloc'; cases hloc'
      simp only [bind, Except.bind]
      refine .inl ⟨c.b, c.i, .mem (c.s.reg ra) info.size false, ?_⟩
      simp [TaintNIFull.step, hB, hI1, hnone]
    | ok q =>
      simp only [bind, Except.bind, Mem.load, hinfo]
      cases hmacc : pm.mem.access q info.size false with
      | error flt =>
        have hnone : (evalSem L ftz ctx (privSizes pm0)).access (c.s.reg ra) info.size = none := by
          rw [hfa]
          cases ha : (evalSem L ftz ctx (privSizes pm0)).access (Eval.fetch regs a) info.size with
          | none => rfl
          | some _ =>
            obtain ⟨_, _, _, _, _, haddr', hloc', hmacc'⟩ := hacc_iff.2 (by simp [ha])
            rw [haddr] at haddr'; cases haddr'; rw [hloc] at hloc'; cases hloc'
            rw [hmacc] at hmacc'; cases hmacc'
        simp only [Except.mapError]
        refine .inl ⟨c.b, c.i, .mem (c.s.reg ra) info.size false, ?_⟩
        simp [TaintNIFull.step, hB, hI1, hnone]
      | ok ko =>
        obtain ⟨k, o⟩ := ko
        have hsome : (evalSem L ftz ctx (privSizes pm0)).access (c.s.reg ra) info.size =
            some (ptr'.alloc, ptr'.off) := by
          have hs := hacc_iff.1 ⟨as, ptr', q, k, o, haddr, hloc, hmacc⟩
          rw [hfa]
          rw [hv] at hs ⊢
          unfold TaintNIFull.Sem.access at hs ⊢
          simp only [evalSem, evalAddr] at hs ⊢
          by_cases hp0 : ptr'.alloc = 0
          · simp [hp0] at hs
          · simp only [hp0, ite_false] at hs ⊢
            by_cases hb : 0 ≤ ptr'.off ∧ ptr'.off + info.size ≤ privSizes pm0 ptr'.alloc
            · simp [hb]
            · simp [hb] at hs
        obtain ⟨alloc, hgeta, hlive, hoff0, hoffn, hk_eq, ho_eq⟩ := access_ok hmacc
        have hpa : ∃ (hklt : k < pm.mem.allocs.size), ptr'.alloc = pm.base + k ∧
            pm.mem.allocs[k]! = alloc ∧ pm.mem.allocs[k] = alloc ∧ ptr'.off = q.off := by
          unfold Concrete.Priv.loc at hloc
          split at hloc
          · simp only [pure, Except.pure, Except.ok.injEq] at hloc; subst hloc
            have := (get?_some hgeta).1; omega
          · split at hloc
            · next hrange =>
              simp only [pure, Except.pure, Except.ok.injEq] at hloc; subst hloc
              have hlt : ptr'.alloc - pm.base < pm.mem.allocs.size := by omega
              have hk' : k = ptr'.alloc - pm.base := by simpa [Nat.add_sub_cancel] using hk_eq
              have hklt : k < pm.mem.allocs.size := by omega
              have hga : pm.mem.allocs[k]? = some alloc := by
                have := (get?_some hgeta).2
                simpa [hk', Nat.add_sub_cancel] using this
              have hge : pm.mem.allocs[k] = alloc := by
                rw [Array.getElem?_eq_getElem hklt] at hga; cases hga; rfl
              exact ⟨hklt, by omega, getElem!_of_getElem? hga, hge, rfl⟩
            · simp [Concrete.unsup] at hloc
        obtain ⟨hklt, hpal, hbang, hgetk, hpoff⟩ := hpa
        let bs := c.s.rd ptr'.alloc ptr'.off info.size
        let c1 : TaintNIFull.Cf Val (UInt8 × UInt8) :=
          ⟨c.b, c.i + 1, c.s.setReg tmp (decBytes L info.size bs)⟩
        have hstep1 : TaintNIFull.step (evalSem L ftz ctx (privSizes pm0)) P
            (evalOrc L ftz ctx P) c = .next c1 := by
          unfold TaintNIFull.step
          rw [hB]; dsimp only
          rw [hI1]; dsimp only
          rw [hsome]; rfl
        obtain ⟨d', s', hunp, hbytes⟩ := unpackBytes_decBytes L info.size bs (rd_length _ _ _ _)
        have hdec_eq : L.decode ty d' s' 0 = L.decode ty alloc.data alloc.state o := by
          refine decode_congr L ty d' s' alloc.data alloc.state 0 o info.size (fun j hj => ?_) hfit
          simp only [Nat.zero_add]
          have hb := hbytes j hj
          have hrd : bs[j]'(by rw [rd_length]; exact hj) =
              (alloc.data.get! (o + j), alloc.state.get! (o + j)) := by
            have h1 := rd_getElem c.s ptr'.alloc ptr'.off info.size j (by rw [rd_length]; exact hj)
            have h2 : ptr'.off + (j : Int) = ((o + j : Nat) : Int) := by omega
            have h3 : o + j < pm.mem.allocs[k].size := by rw [hgetk]; simp [Alloc.size] at hoffn ⊢; omega
            rw [show bs[j]'(by rw [rd_length]; exact hj) = c.s.mem ptr'.alloc (ptr'.off + j) from h1,
              hpal, h2, hcfg.state.mem_eq k hklt (o + j) h3, hgetk]
          rw [hrd] at hb
          refine ⟨hb.1, hb.2.1, fun hp' hu' => hb.2.2 ?_ ?_⟩
          · intro hc; exact hp' (by have := hb.1; rw [hc] at this; exact beq_iff_eq.1 (by simpa using this))
          · intro hc; exact hu' (by have := hb.2.1; rw [hc] at this; exact beq_iff_eq.1 (by simpa using this))
        have hdet2 : evalOpDet L ftz ctx (.decode ty info.size) [c1.s.reg tmp] =
            L.decode ty alloc.data alloc.state o := by
          simp [c1, TaintNIFull.St.setReg, evalOpDet, hunp, hdec_eq]
        dsimp only
        rw [hbang]
        cases hdec : L.decode ty alloc.data alloc.state o with
        | error flt =>
          rw [hdec] at hdet2
          simp only [Except.mapError]
          refine .inr ⟨c1, c.b, c.i + 1, .prim flt, hstep1, ?_⟩
          simp [TaintNIFull.step, evalSem, hB, hI2, hdet2, c1]
        | ok v =>
          rw [hdec] at hdet2
          dsimp only [pure, Except.pure, Except.mapError]
          have hstep2 : TaintNIFull.step (evalSem L ftz ctx (privSizes pm0)) P
              (evalOrc L ftz ctx P) c1 = .next ⟨c.b, c.i + 2, c1.s.setReg d v⟩ := by
            simp [TaintNIFull.step, evalSem, hB, hI2, hdet2, isUndet, c1]
          refine ⟨rfl, ⟨c.b, c.i + 2, c1.s.setReg d v⟩, .inr ⟨c1, hstep1, hstep2⟩, ?_⟩
          exact {
            fn_eq := rfl
            stack_nil := rfl
            allocs_nil := rfl
            loc_eq := hnext
            state := simState_setReg (simState_setTmp hcfg.state _) hd v
          }

private theorem sim_store_step {α : Type} {L : Layout} {ftz : Bool} {p : Eval.Prog}
    {hook : Eval.Hook α} {pm0 pm : Concrete.Priv} {fi : Nat} {f : Eval.PFn}
    {P : TaintNIFull.Prog EvalOp} {loc : Nat → Nat × Nat} {tmp : Nat}
    {consts : Nat → Option Val} {ctx : ThreadCtx} {pc rdst depth steps pend : Nat} {notes : UInt8}
    {regs : Array Val} {acc : α} {c : TaintNIFull.Cf Val (UInt8 × UInt8)}
    {bk : TaintNIFull.Blk EvalOp} {ins : Eval.PI} {ty : Ty} {v a : Eval.Opnd} {al : Option Nat}
    {rv ra : Nat} {info : Info}
    (hcfg : SimCfg pm0 fi f.nregs tmp loc consts
      ⟨ctx, fi, pc, regs, [], rdst, [], depth, steps, notes, pend⟩ pm c)
    (hsh_false : ∀ v, p.shared v = false)
    (hfn_get : p.fns.getD fi default = f)
    (hins_eq : f.code.getD pc default = ins)
    (hop : ins.op = .store ty v a al)
    (hB : P[c.b]? = some bk) (hnext : loc (pc + 1) = (c.b, c.i + 2))
    (hrv : OpndReg f.nregs consts v rv) (hra : OpndReg f.nregs consts a ra)
    (hinfo : L.info ty = .ok info)
    (hI1 : bk.body[c.i]? = some (.op tmp (.encode ty info.size) [rv]))
    (hI2 : bk.body[c.i + 1]? = some (.store ra tmp info.size)) :
    match Eval.step (Concrete.ops L ftz) p hook
      ⟨ctx, fi, pc, regs, [], rdst, [], depth, steps, notes, pend⟩ pm acc with
    | .next t' pm' _ =>
      t'.ctx = ctx ∧ ∃ c',
        Step12 (evalSem L ftz ctx (privSizes pm0)) P (evalOrc L ftz ctx P) c c' ∧
        SimCfg pm0 fi f.nregs tmp loc consts t' pm' c'
    | .stop (.done _) _ _ _ =>
      TaintNIFull.step (evalSem L ftz ctx (privSizes pm0)) P (evalOrc L ftz ctx P) c = .done
    | .stop (.fault _ _) _ _ _ =>
      Fault12 (evalSem L ftz ctx (privSizes pm0)) P (evalOrc L ftz ctx P) c
    | .stop _ _ _ _ => False := by
  unfold Eval.step
  simp only [hfn_get, hins_eq, hop]
  have hfv := simState_opnd hcfg.state hrv
  have hfa := simState_opnd hcfg.state hra
  by_cases hunset : Eval.isUnset (Eval.fetch regs v) = true
  · rw [ite_eq_left hunset]
    refine .inl ⟨c.b, c.i, .prim (.unsupported "use of a local before its definition"), ?_⟩
    simp [TaintNIFull.step, evalSem, hB, hI1, hfv, evalOpDet, hunset]
  · rw [ite_eq_right hunset]
    cases henc : L.encode ty (Eval.fetch regs v) info.size with
    | error eflt =>
      have hstep1 : TaintNIFull.step (evalSem L ftz ctx (privSizes pm0)) P (evalOrc L ftz ctx P) c =
          .fault c.b c.i (.prim eflt) := by
        simp [TaintNIFull.step, evalSem, hB, hI1, hfv, evalOpDet, hunset, henc]
      cases haddr : Eval.address (Eval.fetch regs a) with
      | error _ => exact .inl ⟨_, _, _, hstep1⟩
      | ok ptr =>
        obtain ⟨as, ptr', _, rfl⟩ := address_ok haddr
        simp only [hsh_false, Bool.false_eq_true, ite_false, Concrete.ops, bind, Except.bind]
        cases hloc : pm.loc ptr' with
        | error _ => exact .inl ⟨_, _, _, hstep1⟩
        | ok q =>
          simp only [Mem.store, hinfo, bind, Except.bind]
          cases hmacc : pm.mem.access q info.size true with
          | error _ => simp only [Except.mapError]; exact .inl ⟨_, _, _, hstep1⟩
          | ok ko => simp only [henc, Except.mapError]; exact .inl ⟨_, _, _, hstep1⟩
    | ok dcs =>
      obtain ⟨dc, sc⟩ := dcs
      let bs := (List.range info.size).map fun j => (dc.get! j, sc.get! j)
      let packed := decBytes L info.size bs
      let c1 : TaintNIFull.Cf Val (UInt8 × UInt8) := ⟨c.b, c.i + 1, c.s.setReg tmp packed⟩
      have hstep1 : TaintNIFull.step (evalSem L ftz ctx (privSizes pm0)) P (evalOrc L ftz ctx P) c =
          .next c1 := by
        simp [TaintNIFull.step, evalSem, hB, hI1, hfv, evalOpDet, hunset, henc, isUndet,
          pure, Except.pure, c1, packed, bs]
      have hs1 := simState_setTmp hcfg.state packed
      have hfa1 : c1.s.reg ra = Eval.fetch regs a := simState_opnd hs1 hra
      have hacc_iff := priv_access_iff (L := L) (ftz := ftz) (ctx := ctx) hcfg.state.shape
        (Eval.fetch regs a) info.size true
      cases haddr : Eval.address (Eval.fetch regs a) with
      | error flt =>
        have hnone : (evalSem L ftz ctx (privSizes pm0)).access (c1.s.reg ra) info.size = none := by
          rw [hfa1]
          cases ha : (evalSem L ftz ctx (privSizes pm0)).access (Eval.fetch regs a) info.size with
          | none => rfl
          | some _ =>
            obtain ⟨_, _, _, _, _, haddr', _⟩ := hacc_iff.2 (by simp [ha])
            rw [haddr] at haddr'; cases haddr'
        exact .inr ⟨c1, c.b, c.i + 1, .mem (c1.s.reg ra) info.size true, hstep1,
          by simp [TaintNIFull.step, hB, hI2, hnone, c1]⟩
      | ok ptr =>
        obtain ⟨as, ptr', hv, rfl⟩ := address_ok haddr
        simp only [hsh_false, Bool.false_eq_true, ite_false, Concrete.ops, bind, Except.bind]
        cases hloc : pm.loc ptr' with
        | error flt =>
          have hnone : (evalSem L ftz ctx (privSizes pm0)).access (c1.s.reg ra) info.size = none := by
            rw [hfa1]
            cases ha : (evalSem L ftz ctx (privSizes pm0)).access (Eval.fetch regs a) info.size with
            | none => rfl
            | some _ =>
              obtain ⟨_, _, _, _, _, haddr', hloc', _⟩ := hacc_iff.2 (by simp [ha])
              rw [haddr] at haddr'; cases haddr'; rw [hloc] at hloc'; cases hloc'
          exact .inr ⟨c1, c.b, c.i + 1, .mem (c1.s.reg ra) info.size true, hstep1,
            by simp [TaintNIFull.step, hB, hI2, hnone, c1]⟩
        | ok q =>
          cases hmstore : Mem.store L pm.mem ty (Eval.fetch regs v) q with
          | error flt =>
            have hmacc_err : ∀ ko, pm.mem.access q info.size true ≠ .ok ko := by
              intro ko hko
              simp [Mem.store, hinfo, hko, henc, bind, Except.bind, pure, Except.pure] at hmstore
            have hnone : (evalSem L ftz ctx (privSizes pm0)).access (c1.s.reg ra) info.size = none := by
              rw [hfa1]
              cases ha : (evalSem L ftz ctx (privSizes pm0)).access (Eval.fetch regs a) info.size with
              | none => rfl
              | some _ =>
                obtain ⟨_, _, _, _, _, haddr', hloc', hmacc'⟩ := hacc_iff.2 (by simp [ha])
                rw [haddr] at haddr'; cases haddr'; rw [hloc] at hloc'; cases hloc'
                exact absurd hmacc' (hmacc_err _)
            simp only [hmstore, Except.mapError]
            exact .inr ⟨c1, c.b, c.i + 1, .mem (c1.s.reg ra) info.size true, hstep1,
              by simp [TaintNIFull.step, hB, hI2, hnone, c1]⟩
          | ok m' =>
            simp only [hmstore, Except.mapError, pure, Except.pure]
            obtain ⟨i', dc', sc', alloc, hi', henc', hgeta, hlive, hoff0, hoffn, hm'⟩ :=
              store_ok hmstore
            rw [hinfo] at hi'; cases hi'
            rw [henc] at henc'; cases henc'
            have hpa : q.alloc - firstId < pm.mem.allocs.size ∧
                ptr'.alloc = pm.base + (q.alloc - firstId) ∧ ptr'.off = q.off ∧
                pm.mem.allocs[q.alloc - firstId]? = some alloc := by
              unfold Concrete.Priv.loc at hloc
              split at hloc
              · simp only [pure, Except.pure, Except.ok.injEq] at hloc; subst hloc
                have := (get?_some hgeta).1; omega
              · split at hloc
                · next hrange =>
                  simp only [pure, Except.pure, Except.ok.injEq] at hloc; subst hloc
                  have hlt : ptr'.alloc - pm.base < pm.mem.allocs.size := by omega
                  have hklt : ptr'.alloc - pm.base + firstId - firstId < pm.mem.allocs.size := by
                    rw [Nat.add_sub_cancel]; exact hlt
                  have hga : pm.mem.allocs[ptr'.alloc - pm.base + firstId - firstId]? = some alloc := by
                    have := (get?_some hgeta).2; simpa [Nat.add_sub_cancel] using this
                  have hbase_eq : ptr'.alloc = pm.base + (ptr'.alloc - pm.base + firstId - firstId) := by omega
                  exact ⟨hklt, hbase_eq, rfl, hga⟩
                · simp [Concrete.unsup] at hloc
            obtain ⟨hklt, hpal, hpoff, hgetk?⟩ := hpa
            have hlt' : 0 ≤ q.off ∧ q.off + info.size ≤ alloc.size := ⟨hoff0, hoffn⟩
            have hmacc_ok : pm.mem.access q info.size true = .ok (q.alloc - firstId, q.off.toNat) := by
              rw [access_live pm.mem q info.size true alloc hgeta hlive]
              simp only [hlt', and_self, ite_true]
            have hsome : (evalSem L ftz ctx (privSizes pm0)).access (c1.s.reg ra) info.size =
                some (ptr'.alloc, ptr'.off) := by
              have hs := hacc_iff.1 ⟨as, ptr', q, q.alloc - firstId, q.off.toNat, haddr, hloc, hmacc_ok⟩
              rw [hfa1]
              rw [hv] at hs ⊢
              unfold TaintNIFull.Sem.access at hs ⊢
              simp only [evalSem, evalAddr] at hs ⊢
              by_cases hp0 : ptr'.alloc = 0
              · simp [hp0] at hs
              · simp only [hp0, ite_false] at hs ⊢
                by_cases hb : 0 ≤ ptr'.off ∧ ptr'.off + info.size ≤ privSizes pm0 ptr'.alloc
                · simp [hb]
                · simp [hb] at hs
            have hrt : encBytes L info.size (c1.s.reg tmp) = bs := by
              simp only [c1, TaintNIFull.St.setReg, ite_true, packed, bs]
              exact encBytes_decBytes_inv L info.size dc sc (encode_inv L ty _ info.size dc sc henc)
            let c2 : TaintNIFull.Cf Val (UInt8 × UInt8) :=
              ⟨c.b, c.i + 2, c1.s.wr ptr'.alloc ptr'.off bs⟩
            have hstep2 : TaintNIFull.step (evalSem L ftz ctx (privSizes pm0)) P
                (evalOrc L ftz ctx P) c1 = .next c2 := by
              unfold TaintNIFull.step
              rw [hB]; dsimp only
              rw [hI2]; dsimp only
              rw [hsome]
              simp [evalSem, hrt, c1, c2]
            have hm'_size : m'.allocs.size = pm.mem.allocs.size := by
              unfold Mem.store at hmstore
              simp only [hinfo, hmacc_ok, henc, bind, Except.bind, pure, Except.pure,
                Except.ok.injEq] at hmstore
              subst hmstore; simp
            have hm'_get : ∀ j, m'.allocs[j]? =
                if j = q.alloc - firstId then some (alloc.put q.off.toNat dc sc info.size)
                else pm.mem.allocs[j]? := fun j => by
              have h := hm' (firstId + j)
              simp only [Mem.get?, show ¬ (firstId + j < firstId) by omega, ite_false,
                Nat.add_sub_cancel_left] at h
              have hfq := (get?_some hgeta).1
              by_cases hj : j = q.alloc - firstId
              · rw [ite_eq_left hj]; rw [ite_eq_left (by omega)] at h; exact h
              · rw [ite_eq_right hj]; rw [ite_eq_right (by omega)] at h; exact h
            have hshape' : MemShape pm0 { pm with mem := m' } := by
              obtain ⟨hfirst, hbase, hsz, hall⟩ := hcfg.state.shape
              refine ⟨hfirst, hbase, by simp [hm'_size, hsz], fun j => ?_⟩
              rw [← hall j, hm'_get j]
              split
              · next hj =>
                rw [hj, hgetk?]
                simp [Alloc.put, Alloc.size, size_copyIn]
              · rfl
            have hmem' : ∀ k (hk : k < m'.allocs.size) (o : Nat), o < m'.allocs[k].size →
                (c1.s.wr ptr'.alloc ptr'.off bs).mem (pm.base + k) o =
                  (m'.allocs[k].data.get! o, m'.allocs[k].state.get! o) := by
              intro k hk o ho
              have hk' : k < pm.mem.allocs.size := hm'_size ▸ hk
              rw [wr_get]
              have hmk := hm'_get k
              by_cases hkq : k = q.alloc - firstId
              · have hmk' : m'.allocs[k] = alloc.put q.off.toNat dc sc info.size := by
                  rw [ite_eq_left hkq, Array.getElem?_eq_getElem hk] at hmk
                  exact Option.some.inj hmk
                rw [hmk'] at ho ⊢
                simp only [Alloc.put, Alloc.size, size_copyIn, get!_copyIn] at ho ⊢
                have hblen : bs.length = info.size := by simp [bs]
                have hpk : pm.base + k = ptr'.alloc := by omega
                by_cases hwin : ptr'.off ≤ (o : Int) ∧ (o : Int) < ptr'.off + bs.length
                · have hdcond : pm.base + k = ptr'.alloc ∧ ptr'.off ≤ (o : Int) ∧ (o : Int) < ptr'.off + bs.length :=
                    ⟨hpk, hwin⟩
                  simp only [hdcond]
                  have hci : q.off.toNat + 0 ≤ o ∧ o < q.off.toNat + 0 + info.size := by omega
                  have hdata : o < alloc.data.size := ho
                  have hst : o < alloc.state.size := by rw [alloc.wf]; exact ho
                  rw [ite_eq_left ⟨hci.1, hci.2, hdata⟩, ite_eq_left ⟨hci.1, hci.2, hst⟩]
                  have hidx : ((o : Int) - ptr'.off).toNat = o - q.off.toNat := by omega
                  simp [bs, hidx]
                · have hndcond : ¬ (pm.base + k = ptr'.alloc ∧ ptr'.off ≤ (o : Int) ∧ (o : Int) < ptr'.off + bs.length) :=
                    by omega
                  simp only [hndcond, dite_false]
                  have hci : ¬ (q.off.toNat + 0 ≤ o ∧ o < q.off.toNat + 0 + info.size ∧ o < alloc.data.size) := by omega
                  have hci' : ¬ (q.off.toNat + 0 ≤ o ∧ o < q.off.toNat + 0 + info.size ∧ o < alloc.state.size) := by omega
                  rw [ite_eq_right hci, ite_eq_right hci']
                  have hgetk' : pm.mem.allocs[k] = alloc := by
                    have hq := hgetk?
                    rw [← hkq, Array.getElem?_eq_getElem hk'] at hq
                    exact Option.some.inj hq
                  have hprev := hs1.mem_eq k hk' o (by rw [hgetk']; exact ho)
                  simpa [hgetk'] using hprev
              · have hmk' : m'.allocs[k] = pm.mem.allocs[k] := by
                  rw [ite_eq_right hkq, Array.getElem?_eq_getElem hk, Array.getElem?_eq_getElem hk'] at hmk
                  exact Option.some.inj hmk
                rw [hmk'] at ho ⊢
                have hne : pm.base + k ≠ ptr'.alloc := by omega
                have hnd : ¬ (pm.base + k = ptr'.alloc ∧ ptr'.off ≤ (o : Int) ∧ (o : Int) < ptr'.off + bs.length) :=
                  fun hc => hne hc.1
                simp only [hnd, dite_false]
                exact hs1.mem_eq k hk' o ho
            refine ⟨trivial, c2, .inr ⟨c1, hstep1, hstep2⟩, ?_⟩
            exact {
              fn_eq := rfl
              stack_nil := rfl
              allocs_nil := rfl
              loc_eq := hnext
              state := {
                regs_size := hs1.regs_size
                tmp_ge := hs1.tmp_ge
                consts_disj := hs1.consts_disj
                reg_eq := fun r hr => by rw [TaintNIFull.wr_reg]; exact hs1.reg_eq r hr
                const_eq := fun r cv hcv => by rw [TaintNIFull.wr_reg]; exact hs1.const_eq r cv hcv
                shape := hshape'
                mem_eq := hmem'
              }
            }

private theorem sim_ibin_step {α : Type} {L : Layout} {ftz : Bool} {p : Eval.Prog}
    {hook : Eval.Hook α} {pm0 pm : Concrete.Priv} {fi : Nat} {f : Eval.PFn}
    {P : TaintNIFull.Prog EvalOp} {loc : Nat → Nat × Nat} {tmp : Nat}
    {consts : Nat → Option Val} {ctx : ThreadCtx} {pc rdst depth steps pend : Nat} {notes : UInt8}
    {regs : Array Val} {acc : α} {c : TaintNIFull.Cf Val (UInt8 × UInt8)}
    {bk : TaintNIFull.Blk EvalOp} {ins : Eval.PI} {op : BinOp} {fl : Flags} {lane : Ty}
    {x y : Eval.Opnd} {rx ry : Nat}
    (hcfg : SimCfg pm0 fi f.nregs tmp loc consts
      ⟨ctx, fi, pc, regs, [], rdst, [], depth, steps, notes, pend⟩ pm c)
    (hfn_get : p.fns.getD fi default = f) (hins_eq : f.code.getD pc default = ins)
    (hop : ins.op = .ibin op fl lane x y) (hdiv : DivTyped (.ibin op fl lane x y) regs)
    (hB : P[c.b]? = some bk) (hd : ins.dst < f.nregs) (hnext : loc (pc + 1) = (c.b, c.i + 1))
    (hrx : OpndReg f.nregs consts x rx) (hry : OpndReg f.nregs consts y ry)
    (hI : bk.body[c.i]? = some (.op ins.dst (.ibin op fl lane (ins.note &&& noteApprox != 0)) [rx, ry])) :
    match Eval.step (Concrete.ops L ftz) p hook
      ⟨ctx, fi, pc, regs, [], rdst, [], depth, steps, notes, pend⟩ pm acc with
    | .next t' pm' _ =>
      t'.ctx = ctx ∧ ∃ c',
        Step12 (evalSem L ftz ctx (privSizes pm0)) P (evalOrc L ftz ctx P) c c' ∧
        SimCfg pm0 fi f.nregs tmp loc consts t' pm' c'
    | .stop (.done _) _ _ _ =>
      TaintNIFull.step (evalSem L ftz ctx (privSizes pm0)) P (evalOrc L ftz ctx P) c = .done
    | .stop (.fault _ _) _ _ _ =>
      Fault12 (evalSem L ftz ctx (privSizes pm0)) P (evalOrc L ftz ctx P) c
    | .stop _ _ _ _ => False := by
  have hfx := simState_opnd hcfg.state hrx
  have hfy := simState_opnd hcfg.state hry
  have hdet : evalOpDet L ftz ctx (.ibin op fl lane (ins.note &&& noteApprox != 0))
      ([rx, ry].map c.s.reg) =
      match Eval.fetch regs x, Eval.fetch regs y with
      | .int .., .int .. => Concrete.ibin op fl (Eval.fetch regs x) (Eval.fetch regs y)
      | _, _ =>
        if Eval.isUnset (Eval.fetch regs x) || Eval.isUnset (Eval.fetch regs y) then
          .error (.unsupported "use of a local before its definition")
        else Eval.lift2 (Eval.ibinLane (Concrete.ops L ftz) op fl lane)
          (Eval.fetch regs x) (Eval.fetch regs y) := by
    simp only [List.map_cons, List.map_nil, hfx, hfy, evalOpDet]
    by_cases hdz : (Eval.isDiv op && isZeroInt (Eval.fetch regs y)) = true
    · rw [ite_eq_left hdz]
      simp only [Bool.and_eq_true] at hdz
      obtain ⟨hdivop, hzy⟩ := hdz
      cases hy : Eval.fetch regs y with
      | int w b =>
        rw [hy] at hzy
        simp only [isZeroInt, Bool.and_eq_true, beq_iff_eq] at hzy
        obtain ⟨hokw, rfl⟩ := hzy
        rcases hdiv hdivop w hy hokw with ⟨xv, hx⟩ | hx
        · rw [hx]
          simp only [Concrete.ibin, beq_self_eq_true, hokw, Bool.and_true, ite_true]
          cases op <;> simp [Eval.isDiv] at hdivop <;>
            simp [Int.V.binS, Int.udiv, Int.urem, Int.sdiv, Int.srem]
        · rw [hx]
          have hw64 : w ≤ 64 := by simp [Concrete.okW] at hokw; exact hokw.2
          simp only [Eval.isUnset, Bool.or_false, Bool.false_eq_true, ite_false,
            Eval.lift2, Eval.ibinLane, Eval.choose, Eval.zeroLeaf, hw64, Option.getD_some,
            Concrete.ops, Concrete.ibin, beq_self_eq_true, hokw, Bool.and_true, ite_true]
          cases op <;> simp [Eval.isDiv] at hdivop <;>
            simp [Int.V.binS, Int.udiv, Int.urem, Int.sdiv, Int.srem]
      | _ => rw [hy] at hzy; simp [isZeroInt] at hzy
    · rw [ite_eq_right hdz]
      cases hx : Eval.fetch regs x <;> cases hy : Eval.fetch regs y <;> simp [Eval.isUnset]
  unfold Eval.step
  simp only [hfn_get, hins_eq, hop]
  cases hx : Eval.fetch regs x <;> cases hy : Eval.fetch regs y
  case int.int =>
    simp only [hx, hy] at hdet
    rw [ops_ibin]
    exact sim_put_r hcfg hB hI hd hnext hdet
  all_goals
    by_cases hu : (Eval.isUnset (Eval.fetch regs x) || Eval.isUnset (Eval.fetch regs y)) = true
    · simp only [hx, hy] at hu hdet
      rw [ite_eq_left hu] at hdet ⊢
      have hsim := sim_op_step (L := L) (ftz := ftz) hcfg hB hI hd hnext
      rw [hdet] at hsim; exact .inl ⟨_, _, _, hsim⟩
    · simp only [hx, hy] at hu hdet
      rw [ite_eq_right hu] at hdet ⊢
      dsimp only
      have hsim := sim_op_step (L := L) (ftz := ftz) hcfg hB hI hd hnext
      rw [hdet] at hsim
      cases hr : Eval.lift2 (Eval.ibinLane (Concrete.ops L ftz) op fl lane)
          (Eval.fetch regs x) (Eval.fetch regs y) with
      | error flt =>
        rw [hx, hy] at hr; rw [hr] at hsim ⊢; exact .inl ⟨_, _, _, hsim⟩
      | ok v =>
        rw [hx, hy] at hr; rw [hr] at hsim ⊢
        obtain ⟨c', hst, hcf⟩ := hsim; exact ⟨rfl, c', .inl hst, hcf _⟩

private theorem sim_fbin_step {α : Type} {L : Layout} {ftz : Bool} {p : Eval.Prog}
    {hook : Eval.Hook α} {pm0 pm : Concrete.Priv} {fi : Nat} {f : Eval.PFn}
    {P : TaintNIFull.Prog EvalOp} {loc : Nat → Nat × Nat} {tmp : Nat}
    {consts : Nat → Option Val} {ctx : ThreadCtx} {pc rdst depth steps pend : Nat} {notes : UInt8}
    {regs : Array Val} {acc : α} {c : TaintNIFull.Cf Val (UInt8 × UInt8)}
    {bk : TaintNIFull.Blk EvalOp} {ins : Eval.PI} {op : BinOp} {fl : Flags} {fk : FKind}
    {x y : Eval.Opnd} {rx ry : Nat}
    (hcfg : SimCfg pm0 fi f.nregs tmp loc consts
      ⟨ctx, fi, pc, regs, [], rdst, [], depth, steps, notes, pend⟩ pm c)
    (hfn_get : p.fns.getD fi default = f) (hins_eq : f.code.getD pc default = ins)
    (hop : ins.op = .fbin op fl fk x y)
    (hB : P[c.b]? = some bk) (hd : ins.dst < f.nregs) (hnext : loc (pc + 1) = (c.b, c.i + 1))
    (hrx : OpndReg f.nregs consts x rx) (hry : OpndReg f.nregs consts y ry)
    (hI : bk.body[c.i]? = some (.op ins.dst (.fbin op fl fk (ins.note &&& noteApprox != 0)) [rx, ry])) :
    match Eval.step (Concrete.ops L ftz) p hook
      ⟨ctx, fi, pc, regs, [], rdst, [], depth, steps, notes, pend⟩ pm acc with
    | .next t' pm' _ =>
      t'.ctx = ctx ∧ ∃ c',
        Step12 (evalSem L ftz ctx (privSizes pm0)) P (evalOrc L ftz ctx P) c c' ∧
        SimCfg pm0 fi f.nregs tmp loc consts t' pm' c'
    | .stop (.done _) _ _ _ =>
      TaintNIFull.step (evalSem L ftz ctx (privSizes pm0)) P (evalOrc L ftz ctx P) c = .done
    | .stop (.fault _ _) _ _ _ =>
      Fault12 (evalSem L ftz ctx (privSizes pm0)) P (evalOrc L ftz ctx P) c
    | .stop _ _ _ _ => False := by
  have hfx := simState_opnd hcfg.state hrx
  have hfy := simState_opnd hcfg.state hry
  unfold Eval.step
  simp only [hfn_get, hins_eq, hop]
  cases hx : Eval.fetch regs x <;> cases hy : Eval.fetch regs y
  case flt.flt =>
    rw [ops_fbin]
    exact sim_put_r hcfg hB hI hd hnext (by simp [hfx, hfy, evalOpDet, hx, hy, Eval.isUnset])
  all_goals
    by_cases hu : (Eval.isUnset (Eval.fetch regs x) || Eval.isUnset (Eval.fetch regs y)) = true
    · simp only [hx, hy] at hu
      rw [ite_eq_left hu]
      have hsim := sim_op_step (L := L) (ftz := ftz) hcfg hB hI hd hnext
      simp only [List.map_cons, List.map_nil, hfx, hfy, evalOpDet, hx, hy, hu, ite_true] at hsim
      exact .inl ⟨_, _, _, hsim⟩
    · simp only [hx, hy] at hu
      rw [ite_eq_right hu]
      dsimp only
      have hsim := sim_op_step (L := L) (ftz := ftz) hcfg hB hI hd hnext
      have hdet : evalOpDet L ftz ctx (.fbin op fl fk (ins.note &&& noteApprox != 0))
          ([rx, ry].map c.s.reg) =
          Eval.lift2 (Eval.fbinLane (Concrete.ops L ftz) op fl fk)
            (Eval.fetch regs x) (Eval.fetch regs y) := by
        simp [hfx, hfy, evalOpDet, hx, hy, hu]
      rw [hx, hy] at hdet; rw [hdet] at hsim
      cases hr : Eval.lift2 (Eval.fbinLane (Concrete.ops L ftz) op fl fk)
          (Eval.fetch regs x) (Eval.fetch regs y) with
      | error flt =>
        rw [hx, hy] at hr; rw [hr] at hsim ⊢; exact .inl ⟨_, _, _, hsim⟩
      | ok v =>
        rw [hx, hy] at hr; rw [hr] at hsim ⊢
        obtain ⟨c', hst, hcf⟩ := hsim; exact ⟨rfl, c', .inl hst, hcf _⟩

private theorem sim_icmp_step {α : Type} {L : Layout} {ftz : Bool} {p : Eval.Prog}
    {hook : Eval.Hook α} {pm0 pm : Concrete.Priv} {fi : Nat} {f : Eval.PFn}
    {P : TaintNIFull.Prog EvalOp} {loc : Nat → Nat × Nat} {tmp : Nat}
    {consts : Nat → Option Val} {ctx : ThreadCtx} {pc rdst depth steps pend : Nat} {notes : UInt8}
    {regs : Array Val} {acc : α} {c : TaintNIFull.Cf Val (UInt8 × UInt8)}
    {bk : TaintNIFull.Blk EvalOp} {ins : Eval.PI} {pr : ICmp} {lane : Ty}
    {x y : Eval.Opnd} {rx ry : Nat}
    (hcfg : SimCfg pm0 fi f.nregs tmp loc consts
      ⟨ctx, fi, pc, regs, [], rdst, [], depth, steps, notes, pend⟩ pm c)
    (hfn_get : p.fns.getD fi default = f) (hins_eq : f.code.getD pc default = ins)
    (hop : ins.op = .icmp pr lane x y)
    (hB : P[c.b]? = some bk) (hd : ins.dst < f.nregs) (hnext : loc (pc + 1) = (c.b, c.i + 1))
    (hrx : OpndReg f.nregs consts x rx) (hry : OpndReg f.nregs consts y ry)
    (hI : bk.body[c.i]? = some (.op ins.dst (.icmp pr lane (ins.note &&& noteApprox != 0)) [rx, ry])) :
    match Eval.step (Concrete.ops L ftz) p hook
      ⟨ctx, fi, pc, regs, [], rdst, [], depth, steps, notes, pend⟩ pm acc with
    | .next t' pm' _ =>
      t'.ctx = ctx ∧ ∃ c',
        Step12 (evalSem L ftz ctx (privSizes pm0)) P (evalOrc L ftz ctx P) c c' ∧
        SimCfg pm0 fi f.nregs tmp loc consts t' pm' c'
    | .stop (.done _) _ _ _ =>
      TaintNIFull.step (evalSem L ftz ctx (privSizes pm0)) P (evalOrc L ftz ctx P) c = .done
    | .stop (.fault _ _) _ _ _ =>
      Fault12 (evalSem L ftz ctx (privSizes pm0)) P (evalOrc L ftz ctx P) c
    | .stop _ _ _ _ => False := by
  have hfx := simState_opnd hcfg.state hrx
  have hfy := simState_opnd hcfg.state hry
  unfold Eval.step
  simp only [hfn_get, hins_eq, hop]
  cases hx : Eval.fetch regs x <;> cases hy : Eval.fetch regs y
  case int.int =>
    rw [ops_icmp]
    exact sim_put_r hcfg hB hI hd hnext (by simp [hfx, hfy, evalOpDet, hx, hy, Eval.isUnset])
  all_goals
    by_cases hu : (Eval.isUnset (Eval.fetch regs x) || Eval.isUnset (Eval.fetch regs y)) = true
    · simp only [hx, hy] at hu
      rw [ite_eq_left hu]
      have hsim := sim_op_step (L := L) (ftz := ftz) hcfg hB hI hd hnext
      simp only [List.map_cons, List.map_nil, hfx, hfy, evalOpDet, hx, hy, hu, ite_true] at hsim
      exact .inl ⟨_, _, _, hsim⟩
    · simp only [hx, hy] at hu
      rw [ite_eq_right hu]
      dsimp only
      have hsim := sim_op_step (L := L) (ftz := ftz) hcfg hB hI hd hnext
      have hdet : evalOpDet L ftz ctx (.icmp pr lane (ins.note &&& noteApprox != 0))
          ([rx, ry].map c.s.reg) =
          Eval.lift2 (Eval.icmpLane (Concrete.ops L ftz) pr lane)
            (Eval.fetch regs x) (Eval.fetch regs y) := by
        simp [hfx, hfy, evalOpDet, hx, hy, hu]
      rw [hx, hy] at hdet; rw [hdet] at hsim
      cases hr : Eval.lift2 (Eval.icmpLane (Concrete.ops L ftz) pr lane)
          (Eval.fetch regs x) (Eval.fetch regs y) with
      | error flt =>
        rw [hx, hy] at hr; rw [hr] at hsim ⊢; exact .inl ⟨_, _, _, hsim⟩
      | ok v =>
        rw [hx, hy] at hr; rw [hr] at hsim ⊢
        obtain ⟨c', hst, hcf⟩ := hsim; exact ⟨rfl, c', .inl hst, hcf _⟩

private theorem sim_shuffle_step {α : Type} {L : Layout} {ftz : Bool} {p : Eval.Prog}
    {hook : Eval.Hook α} {pm0 pm : Concrete.Priv} {fi : Nat} {f : Eval.PFn}
    {P : TaintNIFull.Prog EvalOp} {loc : Nat → Nat × Nat} {tmp : Nat}
    {consts : Nat → Option Val} {ctx : ThreadCtx} {pc rdst depth steps pend : Nat} {notes : UInt8}
    {regs : Array Val} {acc : α} {c : TaintNIFull.Cf Val (UInt8 × UInt8)}
    {bk : TaintNIFull.Blk EvalOp} {ins : Eval.PI} {x y : Eval.Opnd} {mask : Shuf} {ud : Val}
    {rx ry : Nat}
    (hcfg : SimCfg pm0 fi f.nregs tmp loc consts
      ⟨ctx, fi, pc, regs, [], rdst, [], depth, steps, notes, pend⟩ pm c)
    (hfn_get : p.fns.getD fi default = f) (hins_eq : f.code.getD pc default = ins)
    (hop : ins.op = .shufflevector x y mask ud)
    (hB : P[c.b]? = some bk) (hd : ins.dst < f.nregs) (hnext : loc (pc + 1) = (c.b, c.i + 1))
    (hrx : OpndReg f.nregs consts x rx) (hry : OpndReg f.nregs consts y ry)
    (hI : bk.body[c.i]? = some (.op ins.dst (.shufflevector mask ud (ins.note &&& noteApprox != 0)) [rx, ry])) :
    match Eval.step (Concrete.ops L ftz) p hook
      ⟨ctx, fi, pc, regs, [], rdst, [], depth, steps, notes, pend⟩ pm acc with
    | .next t' pm' _ =>
      t'.ctx = ctx ∧ ∃ c',
        Step12 (evalSem L ftz ctx (privSizes pm0)) P (evalOrc L ftz ctx P) c c' ∧
        SimCfg pm0 fi f.nregs tmp loc consts t' pm' c'
    | .stop (.done _) _ _ _ =>
      TaintNIFull.step (evalSem L ftz ctx (privSizes pm0)) P (evalOrc L ftz ctx P) c = .done
    | .stop (.fault _ _) _ _ _ =>
      Fault12 (evalSem L ftz ctx (privSizes pm0)) P (evalOrc L ftz ctx P) c
    | .stop _ _ _ _ => False := by
  have hfx := simState_opnd hcfg.state hrx
  have hfy := simState_opnd hcfg.state hry
  unfold Eval.step
  simp only [hfn_get, hins_eq, hop]
  cases hx : Eval.fetch regs x <;> cases hy : Eval.fetch regs y
  case vec.vec as bs =>
    dsimp only
    cases hs : Eval.shuffleVal as bs mask ud with
    | some v =>
      dsimp only
      have hsim := sim_op_step (L := L) (ftz := ftz) hcfg hB hI hd hnext
      have hdet : evalOpDet L ftz ctx (.shufflevector mask ud (ins.note &&& noteApprox != 0))
          ([rx, ry].map c.s.reg) = .ok v := by
        simp only [List.map_cons, List.map_nil, hfx, hfy, evalOpDet, hx, hy, hs]; rfl
      rw [hdet] at hsim
      obtain ⟨c', hst, hcf⟩ := hsim
      exact ⟨rfl, c', .inl hst, hcf _⟩
    | none =>
      dsimp only
      have hsim := sim_op_step (L := L) (ftz := ftz) hcfg hB hI hd hnext
      simp only [List.map_cons, List.map_nil, hfx, hfy, evalOpDet, hx, hy, hs] at hsim
      exact .inl ⟨_, _, _, hsim⟩
  all_goals
    dsimp only
    have hsim := sim_op_step (L := L) (ftz := ftz) hcfg hB hI hd hnext
    simp only [List.map_cons, List.map_nil, hfx, hfy, evalOpDet, hx, hy] at hsim
    exact .inl ⟨_, _, _, hsim⟩

/-- **Single-step concrete evaluator simulation.** Every step of `Eval.step (Concrete.ops L ftz)`
on a single-function, no-call/no-alloca/no-sync program (`ProgSim`, `yieldShared = false`)
simulates `TaintNIFull.step (evalSem L ftz t.ctx (privSizes pm0)) P (evalOrc ...)`:
`.next` advances in 1 or 2 `TaintNIFull` steps preserving `SimCfg`, `.stop (.done _)` matches
`.done`, and `.stop (.fault _ _)` reaches a fault in 1 or 2 steps. -/
theorem eval_step_sim {α : Type} (L : Layout) (ftz : Bool) (p : Eval.Prog) (hook : Eval.Hook α)
    (fi : Nat) (f : Eval.PFn) (P : TaintNIFull.Prog EvalOp) (loc : Nat → Nat × Nat)
    (tmp : Nat) (consts : Nat → Option Val) (pm0 : Concrete.Priv)
    (hps : ProgSim L p fi f P loc tmp consts)
    {t : Eval.Thread} {pm : Concrete.Priv} {acc : α} {c : TaintNIFull.Cf Val (UInt8 × UInt8)}
    (hcfg : SimCfg pm0 fi f.nregs tmp loc consts t pm c) (hok : StepOK p t) :
    match Eval.step (Concrete.ops L ftz) p hook t pm acc with
    | .next t' pm' _ =>
      t'.ctx = t.ctx ∧ ∃ c',
        Step12 (evalSem L ftz t.ctx (privSizes pm0)) P (evalOrc L ftz t.ctx P) c c' ∧
        SimCfg pm0 fi f.nregs tmp loc consts t' pm' c'
    | .stop (.done _) _ _ _ =>
      TaintNIFull.step (evalSem L ftz t.ctx (privSizes pm0)) P (evalOrc L ftz t.ctx P) c = .done
    | .stop (.fault _ _) _ _ _ =>
      Fault12 (evalSem L ftz t.ctx (privSizes pm0)) P (evalOrc L ftz t.ctx P) c
    | .stop _ _ _ _ => False := by
  have hfn_get : p.fns.getD t.fn default = f := by
    rw [hcfg.fn_eq, Array.getD_eq_getD_getElem?, hps.fn_eq]; rfl
  have his := hps.instrs t.pc
  unfold InstrSim at his
  rw [hcfg.loc_eq] at his
  obtain ⟨bk, hB, his⟩ := his
  have hsh_false : ∀ v, p.shared v = false := fun v => by
    cases v <;> simp [Eval.Prog.shared, hps.yieldShared_false]
  obtain ⟨ctx, tfn, pc, regs, allocs, rdst, stack, depth, steps, notes, pend⟩ := t
  have hfn_eq : tfn = fi := hcfg.fn_eq
  have hstack : stack = [] := hcfg.stack_nil
  have hallocs : allocs = [] := hcfg.allocs_nil
  subst hfn_eq hstack hallocs
  simp only [StepOK, hfn_get] at hok
  obtain ⟨hdiv, hret⟩ := hok
  generalize hins_eq : f.code.getD pc default = ins at his hdiv hret
  unfold Eval.step
  simp only [hfn_get, hins_eq]
  cases hop : ins.op with
  | ibin op fl lane x y =>
    rw [hop] at his hdiv
    obtain ⟨hd, hnext, rx, ry, hrx, hry, hI⟩ := his
    have h := sim_ibin_step (L := L) (ftz := ftz) (hook := hook) (acc := acc)
      hcfg hfn_get hins_eq hop hdiv hB hd hnext hrx hry hI
    unfold Eval.step at h; simp only [hfn_get, hins_eq, hop] at h; exact h
  | fbin op fl fk x y =>
    rw [hop] at his
    obtain ⟨hd, hnext, rx, ry, hrx, hry, hI⟩ := his
    have h := sim_fbin_step (L := L) (ftz := ftz) (hook := hook) (acc := acc)
      hcfg hfn_get hins_eq hop hB hd hnext hrx hry hI
    unfold Eval.step at h; simp only [hfn_get, hins_eq, hop] at h; exact h
  | icmp pr lane x y =>
    rw [hop] at his
    obtain ⟨hd, hnext, rx, ry, hrx, hry, hI⟩ := his
    have h := sim_icmp_step (L := L) (ftz := ftz) (hook := hook) (acc := acc)
      hcfg hfn_get hins_eq hop hB hd hnext hrx hry hI
    unfold Eval.step at h; simp only [hfn_get, hins_eq, hop] at h; exact h
  | fcmp pr fl fk x y =>
    rw [hop] at his
    obtain ⟨hd, hnext, rx, ry, hrx, hry, hI⟩ := his
    have hfx := simState_opnd hcfg.state hrx
    have hfy := simState_opnd hcfg.state hry
    dsimp only
    by_cases hu : (Eval.isUnset (Eval.fetch regs x) || Eval.isUnset (Eval.fetch regs y)) = true
    · rw [ite_eq_left hu]
      have hsim := sim_op_step (L := L) (ftz := ftz) hcfg hB hI hd hnext
      simp only [List.map_cons, List.map_nil, hfx, hfy, evalOpDet, hu, ite_true] at hsim
      exact .inl ⟨_, _, _, hsim⟩
    · rw [ite_eq_right hu]
      exact sim_put_r hcfg hB hI hd hnext (by simp [hfx, hfy, evalOpDet, hu])
  | fneg fl fk x =>
    rw [hop] at his
    obtain ⟨hd, hnext, rx, hrx, hI⟩ := his
    have hfx := simState_opnd hcfg.state hrx
    dsimp only
    by_cases hu : Eval.isUnset (Eval.fetch regs x) = true
    · rw [ite_eq_left hu]
      have hsim := sim_op_step (L := L) (ftz := ftz) hcfg hB hI hd hnext
      simp only [List.map_cons, List.map_nil, hfx, evalOpDet, hu, ite_true] at hsim
      exact .inl ⟨_, _, _, hsim⟩
    · rw [ite_eq_right hu]
      exact sim_put_r hcfg hB hI hd hnext (by simp [hfx, evalOpDet, hu]; rfl)
  | freeze x =>
    rw [hop] at his
    obtain ⟨hd, hnext, rx, hrx, hI⟩ := his
    have hfx := simState_opnd hcfg.state hrx
    dsimp only
    by_cases hu : Eval.isUnset (Eval.fetch regs x) = true
    · rw [ite_eq_left hu]
      have hsim := sim_op_step (L := L) (ftz := ftz) hcfg hB hI hd hnext
      simp only [List.map_cons, List.map_nil, hfx, evalOpDet, hu, ite_true] at hsim
      exact .inl ⟨_, _, _, hsim⟩
    · rw [ite_eq_right hu]
      exact sim_put_r hcfg hB hI hd hnext (by simp [hfx, evalOpDet, hu])
  | select cond tv fv pz =>
    rw [hop] at his
    obtain ⟨hd, hnext, rc, rt, re, hrc, hrt, hre, hI⟩ := his
    have hfc := simState_opnd hcfg.state hrc
    have hft := simState_opnd hcfg.state hrt
    have hfe := simState_opnd hcfg.state hre
    dsimp only
    by_cases hu : Eval.isUnset (Eval.fetch regs cond) = true
    · rw [ite_eq_left hu]
      have hsim := sim_op_step (L := L) (ftz := ftz) hcfg hB hI hd hnext
      simp only [List.map_cons, List.map_nil, hfc, hft, hfe, evalOpDet, hu, ite_true] at hsim
      exact .inl ⟨_, _, _, hsim⟩
    · rw [ite_eq_right hu]
      exact sim_put_r hcfg hB hI hd hnext (by simp [hfc, hft, hfe, evalOpDet, hu])
  | cast op fl src dst x pz =>
    rw [hop] at his
    obtain ⟨hd, hnext, rx, hrx, hI⟩ := his
    have hfx := simState_opnd hcfg.state hrx
    dsimp only
    by_cases hu : Eval.isUnset (Eval.fetch regs x) = true
    · rw [ite_eq_left hu]
      have hsim := sim_op_step (L := L) (ftz := ftz) hcfg hB hI hd hnext
      simp only [List.map_cons, List.map_nil, hfx, evalOpDet, hu, ite_true] at hsim
      exact .inl ⟨_, _, _, hsim⟩
    · rw [ite_eq_right hu]
      exact sim_put_r hcfg hB hI hd hnext (by simp [hfx, evalOpDet, hu])
  | gep srcTy fl base idx pz =>
    rw [hop] at his
    obtain ⟨hd, hnext, rb, ris, hrb, hlen, hris, hI⟩ := his
    have hfb := simState_opnd hcfg.state hrb
    have hmap : ris.map c.s.reg = (idx.map (Eval.fetch regs)).toList := by
      refine List.ext_getElem (by simp [hlen]) fun k hk1 hk2 => ?_
      have hk : k < idx.size := by simpa [hlen] using hk1
      simp only [List.getElem_map, Array.getElem_toList, Array.getElem_map]
      exact simState_opnd hcfg.state (hris k hk)
    have hany_unset : (idx.map (Eval.fetch regs)).toList.any Eval.isUnset =
        (idx.map (Eval.fetch regs)).any Eval.isUnset := by
      simp
    have hany_pois : (idx.map (Eval.fetch regs)).toList.any Eval.isPoison =
        (idx.map (Eval.fetch regs)).any Eval.isPoison := by
      simp
    have hany_hp : (idx.map (Eval.fetch regs)).toList.any Eval.hasPoison =
        (idx.map (Eval.fetch regs)).any Eval.hasPoison := by
      simp
    dsimp only
    by_cases hu : (Eval.isUnset (Eval.fetch regs base) || (idx.map (Eval.fetch regs)).any Eval.isUnset) = true
    · rw [ite_eq_left hu]
      have hsim := sim_op_step (L := L) (ftz := ftz) hcfg hB hI hd hnext
      simp only [List.map_cons, hfb, hmap, evalOpDet, hany_unset, hu, ite_true] at hsim
      exact .inl ⟨_, _, _, hsim⟩
    · rw [ite_eq_right hu]
      by_cases hp : (Eval.isPoison (Eval.fetch regs base) || (idx.map (Eval.fetch regs)).any Eval.isPoison) = true
      · rw [ite_eq_left hp]
        have hsim := sim_op_step (L := L) (ftz := ftz) hcfg hB hI hd hnext
        have hdet : evalOpDet L ftz ctx (.gep srcTy fl pz (ins.note &&& noteApprox != 0))
            ((rb :: ris).map c.s.reg) = .ok pz := by
          simp only [List.map_cons, hfb, hmap, evalOpDet, hany_unset, hany_pois, hu, hp,
            ite_false, ite_true]; rfl
        rw [hdet] at hsim
        obtain ⟨c', hst, hcf⟩ := hsim
        exact ⟨rfl, c', .inl hst, hcf _⟩
      · rw [ite_eq_right hp]
        cases hb : Eval.fetch regs base
        case undef =>
          dsimp only
          rw [hb] at hu hp
          by_cases hhp : (idx.map (Eval.fetch regs)).any Eval.hasPoison = true
          · rw [ite_eq_left hhp]
            rw [ops_gep]
            have hsim := sim_op_step (L := L) (ftz := ftz) hcfg hB hI hd hnext
            have hdet : evalOpDet L ftz ctx (.gep srcTy fl pz (ins.note &&& noteApprox != 0))
                ((rb :: ris).map c.s.reg) =
                Concrete.gep L srcTy (Eval.fetch regs base) ((idx.map (Eval.fetch regs)).map Eval.choose) := by
              simp only [List.map_cons, hfb, hmap, evalOpDet, hany_unset, hany_pois, hany_hp,
                hb, hu, hp, hhp, Array.toArray_toList, Bool.false_eq_true, ite_false, ite_true]
            rw [hb] at hdet; rw [hdet] at hsim
            cases hr : Concrete.gep L srcTy (Eval.fetch regs base) ((idx.map (Eval.fetch regs)).map Eval.choose) with
            | error flt =>
              rw [hb] at hr; rw [hr] at hsim ⊢; exact .inl ⟨_, _, _, hsim⟩
            | ok v =>
              rw [hb] at hr; rw [hr] at hsim ⊢
              obtain ⟨c', hst, hcf⟩ := hsim; exact ⟨rfl, c', .inl hst, hcf _⟩
          · rw [ite_eq_right hhp]
            have hsim := sim_op_step (L := L) (ftz := ftz) hcfg hB hI hd hnext
            have hdet : evalOpDet L ftz ctx (.gep srcTy fl pz (ins.note &&& noteApprox != 0))
                ((rb :: ris).map c.s.reg) = .ok (Eval.undefOf pz) := by
              simp only [List.map_cons, hfb, hmap, evalOpDet, hany_unset, hany_pois, hany_hp,
                hb, hu, hp, hhp, Bool.false_eq_true, ite_false]; rfl
            rw [hdet] at hsim
            obtain ⟨c', hst, hcf⟩ := hsim
            exact ⟨rfl, c', .inl hst, hcf _⟩
        all_goals
          dsimp only
          rw [hb] at hu hp
          rw [ops_gep]
          have hsim := sim_op_step (L := L) (ftz := ftz) hcfg hB hI hd hnext
          have hdet : evalOpDet L ftz ctx (.gep srcTy fl pz (ins.note &&& noteApprox != 0))
              ((rb :: ris).map c.s.reg) =
              Concrete.gep L srcTy (Eval.fetch regs base) ((idx.map (Eval.fetch regs)).map Eval.choose) := by
            simp only [List.map_cons, hfb, hmap, evalOpDet, hany_unset, hany_pois, hb, hu, hp,
              Array.toArray_toList, Bool.false_eq_true, ite_false]
          rw [hb] at hdet; rw [hdet] at hsim
          cases hr : Concrete.gep L srcTy (Eval.fetch regs base) ((idx.map (Eval.fetch regs)).map Eval.choose) with
          | error flt =>
            rw [hb] at hr; rw [hr] at hsim ⊢; exact .inl ⟨_, _, _, hsim⟩
          | ok v =>
            rw [hb] at hr; rw [hr] at hsim ⊢
            obtain ⟨c', hst, hcf⟩ := hsim; exact ⟨rfl, c', .inl hst, hcf _⟩
  | extractelement v ix pz =>
    rw [hop] at his
    obtain ⟨hd, hnext, rv, rix, hrv, hrix, hI⟩ := his
    have hfv := simState_opnd hcfg.state hrv
    have hfix := simState_opnd hcfg.state hrix
    dsimp only
    cases hv : Eval.fetch regs v
    case vec es =>
      cases hiv : Eval.fetch regs ix
      case poison =>
        dsimp only
        have hsim := sim_op_step (L := L) (ftz := ftz) hcfg hB hI hd hnext
        have hdet : evalOpDet L ftz ctx (.extractelement pz (ins.note &&& noteApprox != 0))
            ([rv, rix].map c.s.reg) = .ok pz := by
          simp only [List.map_cons, List.map_nil, hfv, hfix, evalOpDet, hv, hiv]; rfl
        rw [hdet] at hsim
        obtain ⟨c', hst, hcf⟩ := hsim
        exact ⟨rfl, c', .inl hst, hcf _⟩
      all_goals
        dsimp only
        cases hi : Eval.indexOf (Eval.fetch regs ix) with
        | some k =>
          rw [hiv] at hi; rw [hi]; dsimp only
          have hsim := sim_op_step (L := L) (ftz := ftz) hcfg hB hI hd hnext
          have hdet : evalOpDet L ftz ctx (.extractelement pz (ins.note &&& noteApprox != 0))
              ([rv, rix].map c.s.reg) = .ok (es.getD k pz) := by
            simp only [List.map_cons, List.map_nil, hfv, hfix, evalOpDet, hv, hiv, hi]; rfl
          rw [hdet] at hsim
          obtain ⟨c', hst, hcf⟩ := hsim
          exact ⟨rfl, c', .inl hst, hcf _⟩
        | none =>
          rw [hiv] at hi; rw [hi]; dsimp only
          have hsim := sim_op_step (L := L) (ftz := ftz) hcfg hB hI hd hnext
          simp only [List.map_cons, List.map_nil, hfv, hfix, evalOpDet, hv, hiv, hi] at hsim
          exact .inl ⟨_, _, _, hsim⟩
    all_goals
      dsimp only
      have hsim := sim_op_step (L := L) (ftz := ftz) hcfg hB hI hd hnext
      simp only [List.map_cons, List.map_nil, hfv, hfix, evalOpDet, hv] at hsim
      exact .inl ⟨_, _, _, hsim⟩
  | insertelement v e ix pz =>
    rw [hop] at his
    obtain ⟨hd, hnext, rv, re, rix, hrv, hre, hrix, hI⟩ := his
    have hfv := simState_opnd hcfg.state hrv
    have hfe := simState_opnd hcfg.state hre
    have hfix := simState_opnd hcfg.state hrix
    dsimp only
    by_cases hun : (Eval.isUnset (Eval.fetch regs v) || Eval.isUnset (Eval.fetch regs e) || Eval.isUnset (Eval.fetch regs ix)) = true
    · simp only [hun, ↓reduceIte]
      have hsim := sim_op_step (L := L) (ftz := ftz) hcfg hB hI hd hnext
      simp only [List.map_cons, List.map_nil, hfv, hfe, hfix, evalOpDet, hun, ↓reduceIte] at hsim
      exact .inl ⟨_, _, _, hsim⟩
    · have hun' : (Eval.isUnset (Eval.fetch regs v) || Eval.isUnset (Eval.fetch regs e) || Eval.isUnset (Eval.fetch regs ix)) = false :=
        Bool.eq_false_iff.mpr hun
      simp only [hun', Bool.false_eq_true, ↓reduceIte]
      cases hv : Eval.fetch regs v
      case vec es =>
        cases hiv : Eval.fetch regs ix
        case poison =>
          dsimp only
          have hsim := sim_op_step (L := L) (ftz := ftz) hcfg hB hI hd hnext
          have hdet : evalOpDet L ftz ctx (.insertelement pz (ins.note &&& noteApprox != 0))
              ([rv, re, rix].map c.s.reg) = .ok pz := by
            simp only [List.map_cons, List.map_nil, hfv, hfe, hfix, evalOpDet]
            rw [hun']; simp only [Bool.false_eq_true, ↓reduceIte, hv, hiv]; rfl
          rw [hdet] at hsim
          obtain ⟨c', hst, hcf⟩ := hsim
          exact ⟨rfl, c', .inl hst, hcf _⟩
        all_goals
          dsimp only
          cases hi : Eval.indexOf (Eval.fetch regs ix) with
          | some k =>
            rw [hiv] at hi; rw [hi]; dsimp only
            have hsim := sim_op_step (L := L) (ftz := ftz) hcfg hB hI hd hnext
            have hdet : evalOpDet L ftz ctx (.insertelement pz (ins.note &&& noteApprox != 0))
                ([rv, re, rix].map c.s.reg) =
                .ok (if k < es.size then .vec (es.set! k (Eval.fetch regs e)) else pz) := by
              simp only [List.map_cons, List.map_nil, hfv, hfe, hfix, evalOpDet]
              rw [hun']; simp only [Bool.false_eq_true, ↓reduceIte, hv, hiv, hi]; rfl
            rw [hdet] at hsim
            obtain ⟨c', hst, hcf⟩ := hsim
            exact ⟨rfl, c', .inl hst, hcf _⟩
          | none =>
            rw [hiv] at hi; rw [hi]; dsimp only
            have hsim := sim_op_step (L := L) (ftz := ftz) hcfg hB hI hd hnext
            simp only [List.map_cons, List.map_nil, hfv, hfe, hfix, evalOpDet] at hsim
            rw [hun'] at hsim
            simp only [Bool.false_eq_true, ↓reduceIte, hv, hiv, hi] at hsim
            exact .inl ⟨_, _, _, hsim⟩
      all_goals
        dsimp only
        have hsim := sim_op_step (L := L) (ftz := ftz) hcfg hB hI hd hnext
        simp only [List.map_cons, List.map_nil, hfv, hfe, hfix, evalOpDet] at hsim
        rw [hun'] at hsim
        simp only [Bool.false_eq_true, ↓reduceIte, hv] at hsim
        exact .inl ⟨_, _, _, hsim⟩
  | shufflevector x y mask ud =>
    rw [hop] at his
    obtain ⟨hd, hnext, rx, ry, hrx, hry, hI⟩ := his
    have h := sim_shuffle_step (L := L) (ftz := ftz) (hook := hook) (acc := acc)
      hcfg hfn_get hins_eq hop hB hd hnext hrx hry hI
    unfold Eval.step at h; simp only [hfn_get, hins_eq, hop] at h; exact h
  | extractvalue x idx =>
    rw [hop] at his
    obtain ⟨hd, hnext, rx, hrx, hI⟩ := his
    have hfx := simState_opnd hcfg.state hrx
    dsimp only
    exact sim_put_r hcfg hB hI hd hnext (by simp [hfx, evalOpDet])
  | insertvalue x e idx =>
    rw [hop] at his
    obtain ⟨hd, hnext, rx, re, hrx, hre, hI⟩ := his
    have hfx := simState_opnd hcfg.state hrx
    have hfe := simState_opnd hcfg.state hre
    dsimp only
    by_cases hun : (Eval.isUnset (Eval.fetch regs x) || Eval.isUnset (Eval.fetch regs e)) = true
    · simp only [hun, ↓reduceIte]
      have hsim := sim_op_step (L := L) (ftz := ftz) hcfg hB hI hd hnext
      simp only [List.map_cons, List.map_nil, hfx, hfe, evalOpDet, hun, ↓reduceIte] at hsim
      exact .inl ⟨_, _, _, hsim⟩
    · have hun' : (Eval.isUnset (Eval.fetch regs x) || Eval.isUnset (Eval.fetch regs e)) = false :=
        Bool.eq_false_iff.mpr hun
      simp only [hun', Bool.false_eq_true, ↓reduceIte]
      exact sim_put_r hcfg hB hI hd hnext (by simp [hfx, hfe, evalOpDet, hun'])
  | load ty a al =>
    rw [hop] at his
    obtain ⟨hd, hnext, ra, info, hra, hinfo, hfit, hI1, hI2⟩ := his
    exact sim_load_step hcfg hsh_false hB hd hnext hra hinfo hfit hI1 hI2
  | store ty v a al =>
    rw [hop] at his
    obtain ⟨hnext, rv, ra, info, hrv, hra, hinfo, hI1, hI2⟩ := his
    have h := sim_store_step (L := L) (ftz := ftz) (hook := hook) (acc := acc)
      hcfg hsh_false hfn_get hins_eq hop hB hnext hrv hra hinfo hI1 hI2
    unfold Eval.step at h
    simp only [hfn_get, hins_eq, hop] at h
    exact h
  | br e =>
    dsimp only
    rw [hop] at his
    obtain ⟨hnone, tgt, hterm, hedge⟩ := his
    obtain ⟨c', hj, hcf⟩ := sim_jump_step hcfg hedge
    exact ⟨rfl, c', .inl (by simp [TaintNIFull.step, hB, hnone, hterm, hj]), hcf⟩
  | condbr cond te fe =>
    dsimp only
    rw [hop] at his
    obtain ⟨hnone, rc, tt, tf, hrc, hterm, hte, hfe⟩ := his
    have hfc := simState_opnd hcfg.state hrc
    cases hc : Eval.fetch regs cond with
    | int w b =>
      dsimp only
      by_cases hb : (b &&& 1 != 0) = true
      · rw [ite_eq_left hb]
        obtain ⟨c', hj, hcf⟩ := sim_jump_step hcfg hte
        exact ⟨rfl, c', .inl (by simp [TaintNIFull.step, hB, hnone, hterm, evalSem, evalTsel, hfc, hc, hb, hj]), hcf⟩
      · rw [ite_eq_right hb]
        obtain ⟨c', hj, hcf⟩ := sim_jump_step hcfg hfe
        exact ⟨rfl, c', .inl (by simp [TaintNIFull.step, hB, hnone, hterm, evalSem, evalTsel, hfc, hc, hb, hj]), hcf⟩
    | _ =>
      dsimp only
      by_cases hu : Eval.isUnset (Eval.fetch regs cond) = true
      · simp only [hc] at hu
        rw [ite_eq_left hu]
        refine .inl ⟨c.b, c.i, .prim (.unsupported "use of a local before its definition"), ?_⟩
        simp [TaintNIFull.step, hB, hnone, hterm, evalSem, evalTsel, hfc, hc, hu]
      · simp only [hc] at hu
        rw [ite_eq_right hu]
        refine .inl ⟨c.b, c.i, .prim (.poisonUse "branch condition"), ?_⟩
        simp [TaintNIFull.step, hB, hnone, hterm, evalSem, evalTsel, hfc, hc, hu]
  | switch cond dflt cases =>
    dsimp only
    rw [hop] at his
    obtain ⟨hnone, rc, td, ts, hrc, hterm, hdflt, hlen, hcases⟩ := his
    have hfc := simState_opnd hcfg.state hrc
    cases hc : Eval.fetch regs cond with
    | int w b =>
      dsimp only
      obtain ⟨tgt, htgt, hedge⟩ := switch_edgeMatch hdflt cases.toList ts b (by simpa using hlen)
        (fun k hk => by simpa using hcases k (by simpa using hk))
      obtain ⟨c', hj, hcf⟩ := sim_jump_step hcfg hedge
      rw [array_find?_eq_list]
      exact ⟨rfl, c', .inl (by simp [TaintNIFull.step, hB, hnone, hterm, evalSem, evalTsel, hfc, hc, htgt, hj]), hcf⟩
    | wide w lo hi =>
      dsimp only
      by_cases hhi : (hi == 0) = true
      · rw [ite_eq_left hhi]
        obtain ⟨tgt, htgt, hedge⟩ := switch_edgeMatch hdflt cases.toList ts lo (by simpa using hlen)
          (fun k hk => by simpa using hcases k (by simpa using hk))
        obtain ⟨c', hj, hcf⟩ := sim_jump_step hcfg hedge
        rw [array_find?_eq_list]
        exact ⟨rfl, c', .inl (by simp [TaintNIFull.step, hB, hnone, hterm, evalSem, evalTsel, hfc, hc, hhi, htgt, hj]), hcf⟩
      · rw [ite_eq_right hhi]
        obtain ⟨c', hj, hcf⟩ := sim_jump_step hcfg hdflt
        exact ⟨rfl, c', .inl (by simp [TaintNIFull.step, hB, hnone, hterm, evalSem, evalTsel, hfc, hc, hhi, hj]), hcf⟩
    | _ =>
      dsimp only
      by_cases hu : Eval.isUnset (Eval.fetch regs cond) = true
      · simp only [hc] at hu
        rw [ite_eq_left hu]
        refine .inl ⟨c.b, c.i, .prim (.unsupported "use of a local before its definition"), ?_⟩
        simp [TaintNIFull.step, hB, hnone, hterm, evalSem, evalTsel, hfc, hc, hu]
      · simp only [hc] at hu
        rw [ite_eq_right hu]
        refine .inl ⟨c.b, c.i, .prim (.poisonUse "switch condition"), ?_⟩
        simp [TaintNIFull.step, hB, hnone, hterm, evalSem, evalTsel, hfc, hc, hu]
  | ret rv =>
    dsimp only
    rw [hop] at his hret
    obtain ⟨hnone, hterm⟩ := his
    cases rv with
    | none =>
      simp [TaintNIFull.step, hB, hnone, hterm]
    | some v =>
      simp only [RetDefined] at hret
      simp [Option.any, hret, TaintNIFull.step, hB, hnone, hterm]
  | fault flt =>
    dsimp only
    rw [hop] at his
    rcases his with ⟨rfl, hnone, hterm⟩ | ⟨d, hI⟩
    · refine .inl ⟨c.b, c.i, .unreachable, ?_⟩
      simp [TaintNIFull.step, hB, hnone, hterm]
    · refine .inl ⟨c.b, c.i, .prim flt, ?_⟩
      simp [TaintNIFull.step, evalSem, hB, hI, evalOpDet]
  | _ =>
    rw [hop] at his; exact his.elim

/-- **Multi-step concrete evaluator simulation.** Any terminating `Eval.run (Concrete.ops L ftz)`
on the single-function fragment reaches the corresponding terminal result in `TaintNIFull.Reach`
under `evalSem` and `evalOrc`. -/
theorem eval_run_reach {α : Type} (L : Layout) (ftz : Bool) (p : Eval.Prog) (hook : Eval.Hook α)
    (fi : Nat) (f : Eval.PFn) (P : TaintNIFull.Prog EvalOp) (loc : Nat → Nat × Nat)
    (tmp : Nat) (consts : Nat → Option Val) (pm0 : Concrete.Priv)
    (hps : ProgSim L p fi f P loc tmp consts) :
    ∀ (n : Nat) {t : Eval.Thread} {pm : Concrete.Priv} {acc : α}
      {c : TaintNIFull.Cf Val (UInt8 × UInt8)} {ev : ThreadEvent} {t' : Eval.Thread}
      {pm' : Concrete.Priv} {acc' : α},
      SimCfg pm0 fi f.nregs tmp loc consts t pm c →
      RunOK L ftz p n t pm →
      Eval.run (Concrete.ops L ftz) p hook n t pm acc = .stop ev t' pm' acc' →
      match ev with
      | .done _ => TaintNIFull.Reach (evalSem L ftz t.ctx (privSizes pm0)) P (evalOrc L ftz t.ctx P) c .done
      | .fault _ _ => ∃ b i flt, TaintNIFull.Reach (evalSem L ftz t.ctx (privSizes pm0)) P (evalOrc L ftz t.ctx P) c (.fault b i flt)
      | _ => False
  | 0, _, _, _, _, _, _, _, _, _, _, hrun => by simp [Eval.run] at hrun
  | n + 1, t, pm, acc, c, ev, t', pm', acc', hcfg, hrok, hrun => by
    simp only [Eval.run] at hrun
    obtain ⟨hok, hrok'⟩ := hrok
    have hsim := eval_step_sim L ftz p hook fi f P loc tmp consts pm0 hps (acc := acc) hcfg hok
    have hirr := Eval.step_hook_irrelevant (Concrete.ops L ftz) p hook (fun _ _ _ _ => ()) t pm acc ()
    cases hst : Eval.step (Concrete.ops L ftz) p hook t pm acc with
    | next t₁ pm₁ acc₁ =>
      rw [hst] at hsim hrun hirr
      obtain ⟨hctx, c₁, h12, hcfg₁⟩ := hsim
      have hrok₁ : RunOK L ftz p n t₁ pm₁ := by
        cases hst0 : Eval.step (Concrete.ops L ftz) p (fun _ _ _ _ => ()) t pm () with
        | next t₀ pm₀ _ =>
          rw [hst0] at hirr hrok'
          simp only [Eval.Out.forget, Prod.mk.injEq] at hirr
          obtain ⟨-, rfl, rfl⟩ := hirr
          exact hrok'
        | stop _ _ _ _ => rw [hst0] at hirr; simp [Eval.Out.forget] at hirr
      have hih := eval_run_reach L ftz p hook fi f P loc tmp consts pm0 hps n hcfg₁ hrok₁ hrun
      rw [hctx] at hih
      cases ev with
      | done _ => exact step12_reach h12 hih
      | fault _ _ =>
        obtain ⟨b, i, flt, hr⟩ := hih
        exact ⟨b, i, flt, step12_reach h12 hr⟩
      | _ => exact hih
    | stop e₁ t₁ pm₁ acc₁ =>
      rw [hst] at hsim hrun
      cases hrun
      cases ev with
      | done _ => exact .done hsim
      | fault _ _ => exact fault12_reach hsim
      | _ => exact hsim

/-! ## End-to-end concrete noninterference (`eval_ni_bits`, `eval_ni_concrete`) -/

/-- **End-to-end noninterference for `evalSem` and `bitsMon`.** Any DEFINITE fault reached by
`MonitorSound.bitsMon` on `evalSem` (with `IR.CFG.regions` via `progRg` and a root table checked
by `rootsOKB`) implies every terminating run from an exact-agreeing state under *any* oracle
`orc₂` (any approximate math, any undef/freeze choices, any generated bytes) reaches the same
fault or faults earlier. -/
theorem eval_ni_bits (L : Layout) (ftz : Bool) (ctx : ThreadCtx) (sizes : Nat → Int)
    (cls : EvalOp → Lvl) (hcls : ∀ k, cls k ≠ .exact)
    {P : TaintNIFull.Prog EvalOp} {rt : Nat → Option (List Nat)}
    (hrt : rootsOKB (evalSem L ftz ctx sizes) P rt = true)
    {orc₁ orc₂ : Nat → Nat → List Val → Val}
    {m : TaintNIFull.MCf Val (UInt8 × UInt8) Sh Sh} {b i : Nat} {f : TaintNIFull.Flt Fault Val}
    (h₁ : TaintNIFull.MReach (evalSem L ftz ctx sizes)
      (MonitorSound.bitsMon (evalSem L ftz ctx sizes) (evalDeps L ftz ctx sizes) cls)
      P (tabsOf P rt) orc₁ m (b, i, f))
    (hpc : m.pc = none)
    {s₂ : TaintNIFull.St Val (UInt8 × UInt8)}
    (hr : ∀ r, (m.τ.reg r).bitsExact = true → m.c.s.reg r = s₂.reg r)
    (hm : ∀ α o, (m.τ.mem α o).bitsExact = true → m.c.s.mem α o = s₂.mem α o)
    (hroot : TaintNIFull.RootInv (evalSem L ftz ctx sizes) P (tabsOf P rt) s₂)
    {r₂ : TaintNIFull.Res Val (UInt8 × UInt8) Fault}
    (h₂ : TaintNIFull.Reach (evalSem L ftz ctx sizes) P orc₂ ⟨m.c.b, m.c.i, s₂⟩ r₂) :
    TaintNIFull.SameOrEarlierFault (evalSem L ftz ctx sizes)
      (MonitorSound.bitsMon (evalSem L ftz ctx sizes) (evalDeps L ftz ctx sizes) cls)
      P (tabsOf P rt) orc₁ m b i f r₂ :=
  MonitorSound.ni_bits (evalSem L ftz ctx sizes) (evalSem_ok L ftz ctx sizes)
    (evalDeps L ftz ctx sizes) cls hcls ((rootsOKB_iff _ _ _).1 hrt) (regions_ok P rt)
    h₁ hpc hr hm hroot h₂

/-- **Concrete evaluator noninterference.** Combining `eval_ni_bits` and `eval_run_reach`: if
`bitsMon` on `evalSem` reaches a DEFINITE fault from `m`, then any terminating concrete
`Eval.run (Concrete.ops L ftz)` from a corresponding exact-agreeing thread and memory state
must stop at a fault (it never returns normally). -/
theorem eval_ni_concrete {α : Type} (L : Layout) (ftz : Bool) (p : Eval.Prog) (hook : Eval.Hook α)
    (fi : Nat) (f : Eval.PFn) (P : TaintNIFull.Prog EvalOp) (loc : Nat → Nat × Nat)
    (tmp : Nat) (consts : Nat → Option Val) (pm0 : Concrete.Priv)
    (hps : ProgSim L p fi f P loc tmp consts)
    (cls : EvalOp → Lvl) (hcls : ∀ k, cls k ≠ .exact)
    {rt : Nat → Option (List Nat)}
    {t₂ : Eval.Thread} {pm₂ : Concrete.Priv} {acc : α}
    (hrt : rootsOKB (evalSem L ftz t₂.ctx (privSizes pm0)) P rt = true)
    {orc₁ : Nat → Nat → List Val → Val}
    {m : TaintNIFull.MCf Val (UInt8 × UInt8) Sh Sh} {b i : Nat} {flt : TaintNIFull.Flt Fault Val}
    (h₁ : TaintNIFull.MReach (evalSem L ftz t₂.ctx (privSizes pm0))
      (MonitorSound.bitsMon (evalSem L ftz t₂.ctx (privSizes pm0))
        (evalDeps L ftz t₂.ctx (privSizes pm0)) cls)
      P (tabsOf P rt) orc₁ m (b, i, flt))
    (hpc : m.pc = none)
    {s₂ : TaintNIFull.St Val (UInt8 × UInt8)}
    (hcfg : SimCfg pm0 fi f.nregs tmp loc consts t₂ pm₂ ⟨m.c.b, m.c.i, s₂⟩)
    (hr : ∀ r, (m.τ.reg r).bitsExact = true → m.c.s.reg r = s₂.reg r)
    (hm : ∀ α o, (m.τ.mem α o).bitsExact = true → m.c.s.mem α o = s₂.mem α o)
    (hroot : TaintNIFull.RootInv (evalSem L ftz t₂.ctx (privSizes pm0)) P (tabsOf P rt) s₂)
    {n : Nat} {ev : ThreadEvent} {t₂' : Eval.Thread} {pm₂' : Concrete.Priv} {acc' : α}
    (hrok : RunOK L ftz p n t₂ pm₂)
    (hrun : Eval.run (Concrete.ops L ftz) p hook n t₂ pm₂ acc = .stop ev t₂' pm₂' acc') :
    ∃ flt' line, ev = .fault flt' line := by
  have hreach := eval_run_reach L ftz p hook fi f P loc tmp consts pm0 hps n hcfg hrok hrun
  cases ev with
  | fault flt' line => exact ⟨flt', line, rfl⟩
  | done _ =>
    obtain ⟨_, _, _, h⟩ :=
      (eval_ni_bits L ftz t₂.ctx (privSizes pm0) cls hcls hrt h₁ hpc hr hm hroot hreach).isFault
    cases h
  | _ =>
    exact hreach.elim

end AIRLean.Sem.EvalModel
