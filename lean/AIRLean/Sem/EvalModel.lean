import AIRLean.Taint.TaintNIFull
import AIRLean.Sem.MonitorSound
import AIRLean.Sem.Concrete
import AIRLean.Sem.Mem
import AIRLean.Sem.ProofUtil
import AIRLean.IR.CFG
import AIRLean.IR.EvalDomain

/-!
# The concrete evaluator as a `TaintNIFull.Sem` model

Instantiates `TaintNIFull.Sem` directly from `Sem.Eval` and `Sem.Concrete.ops` (`evalSem`),
proves its model obligations (`evalSem_ok`, `evalDeps`), connects `IR.CFG.regions` (`regions_ok`)
and a decidable root-table checker (`rootsOKB`, `rootsOKB_iff`), proves a concrete simulation
from `Eval.step` / `Eval.run` into `TaintNIFull.step` / `TaintNIFull.Reach` (`eval_step_sim`,
`eval_run_reach`), and instantiates `MonitorSound.ni_bits` end-to-end (`eval_ni_bits`,
`eval_ni_concrete`).
-/

namespace AIRLean.Sem.EvalModel
open AIRLean.IR AIRLean.Sem AIRLean.Sem.Eval AIRLean.Sem.Shadow AIRLean.Sem.ProofUtil

/-! ## Byte encoding and decoding through `Layout` -/

/-- Recover a scalar storage type from a value. -/
def scalarTyOf : Val → Option Ty
  | .int w _ => some (.int w)
  | .flt k _ => some (.float k)
  | .ptr as _ => some (.ptr (.int 8) as)
  | .poison t | .undef t => some t
  | _ => none

/-- Recover a storage type from a value when encoding directly. -/
def valTyOf : Val → Option Ty
  | .vec es => es[0]?.bind fun e => (scalarTyOf e).map (.vec es.size)
  | v => scalarTyOf v

/-- Pack one `(data, state)` byte pair losslessly into an `i16` value. -/
def packBytePair (p : UInt8 × UInt8) : Val := .int 16 (p.1.toUInt64 + p.2.toUInt64 * 256)

/-- Unpack a `(data, state)` byte pair from `packBytePair` (else `(0, stUndef)`). -/
def unpackBytePair : Val → UInt8 × UInt8
  | .int 16 w => (w.toUInt8, (w / 256).toUInt8)
  | _ => (0, stUndef)

private theorem unpackBytePair_pack (p : UInt8 × UInt8) : unpackBytePair (packBytePair p) = p := by
  rcases p with ⟨d, s⟩
  have hd := d.toNat_lt; have hs := s.toNat_lt; have h256 : (256 : UInt64).toNat = 256 := rfl
  simp only [unpackBytePair, packBytePair, Prod.mk.injEq]
  constructor <;> (apply UInt8.toNat_inj.mp; simp only [UInt64.toNat_toUInt8, UInt64.toNat_div,
    UInt64.toNat_add, UInt64.toNat_mul, UInt8.toNat_toUInt64, h256]; omega)

/-- Encode `v` as `n` `(data, state)` byte pairs (length always `n`). -/
def encBytes (L : Layout) (n : Nat) (v : Val) : List (UInt8 × UInt8) :=
  match v with
  | .agg es =>
    if es.size == n then (List.range n).map fun i => unpackBytePair (es.getD i (.undef (.int 8)))
    else List.replicate n (0, stUndef)
  | _ => match valTyOf v with
    | some t => match L.encode t v n with
      | .ok (d, s) => (List.range n).map fun i => (d.get! i, s.get! i)
      | .error _ => List.replicate n (0, stUndef)
    | none => List.replicate n (0, stUndef)

/-- Decode `n` `(data, state)` byte pairs losslessly into an `n`-element byte-pair aggregate. -/
def decBytes (_L : Layout) (n : Nat) (bs : List (UInt8 × UInt8)) : Val :=
  .agg ((Array.range n).map fun i => packBytePair (bs.getD i (0, stUndef)))

/-- Unpack an `n`-element byte-pair aggregate back into `(data, state)` `ByteArray`s. -/
def unpackBytes (_L : Layout) (n : Nat) (v : Val) : Option (ByteArray × ByteArray) :=
  match v with
  | .agg es =>
    if es.size == n then
      let ps := (Array.range n).map fun i => unpackBytePair (es.getD i (.undef (.int 8)))
      some (⟨ps.map Prod.fst⟩, ⟨ps.map Prod.snd⟩)
    else none
  | _ => none

theorem encBytes_length (L : Layout) (n : Nat) (v : Val) : (encBytes L n v).length = n := by
  unfold encBytes; split <;> (try split) <;> (try split) <;> simp

/-- Round-tripping any `n`-byte chunk `(d, s)` through `decBytes` and `encBytes` is the identity. -/
theorem encBytes_decBytes_inv (L : Layout) (n : Nat) (d s : ByteArray) :
    let bs := (List.range n).map fun i => (d.get! i, s.get! i)
    encBytes L n (decBytes L n bs) = bs := by
  intro bs
  unfold encBytes decBytes
  simp only [Array.size_map, Array.size_range, beq_self_eq_true, ite_true]
  refine List.ext_getElem (by simp [bs]) fun i h1 _ => ?_
  have hin : i < n := by simpa using h1
  simp only [List.getElem_map, List.getElem_range, bs, Array.getD_eq_getD_getElem?,
    Array.getElem?_map, Array.getElem?_range, hin, ↓reduceIte, Option.map_some, Option.getD_some,
    unpackBytePair_pack, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range]

/-- Unpacking `decBytes L n bs` preserves every byte's data and state at every index `i < n`. -/
theorem unpackBytes_decBytes (L : Layout) (n : Nat) (bs : List (UInt8 × UInt8)) (hl : bs.length = n) :
    ∃ d' s', unpackBytes L n (decBytes L n bs) = some (d', s') ∧
      ∀ i (hi : i < n), d'.get! i = (bs[i]'(hl ▸ hi)).1 ∧ s'.get! i = (bs[i]'(hl ▸ hi)).2 := by
  let es := (Array.range n).map fun i => packBytePair (bs.getD i (0, stUndef))
  let ps := (Array.range n).map fun i => unpackBytePair (es.getD i (.undef (.int 8)))
  refine ⟨⟨ps.map Prod.fst⟩, ⟨ps.map Prod.snd⟩,
    by unfold unpackBytes decBytes; simp only [Array.size_map, Array.size_range, beq_self_eq_true, ite_true, es, ps],
    fun i hi => ?_⟩
  have hpi : ps[i]'(by simp [ps, hi]) = bs[i]'(hl ▸ hi) := by
    simp [ps, es, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, hi, hl ▸ hi, unpackBytePair_pack]
  have hd : (⟨ps.map Prod.fst⟩ : ByteArray).get! i = (ps[i]'(by simp [ps, hi])).1 := by
    simp [ByteArray.get!, Array.getD_eq_getD_getElem?, ps, hi]
  have hs : (⟨ps.map Prod.snd⟩ : ByteArray).get! i = (ps[i]'(by simp [ps, hi])).2 := by
    simp [ByteArray.get!, Array.getD_eq_getD_getElem?, ps, hi]
  rw [hd, hs, hpi]; exact ⟨rfl, rfl⟩

/-- `Layout.readF` at type `t` reads only bytes within `[o, o + n)`. -/
def FitsRead (L : Layout) : Nat → Ty → Nat → Prop
  | 0, _, _ => True
  | fuel + 1, t, n =>
    match L.resolve t with
    | .vec k e => match L.resolve e with
      | .int 1 => (k + 7) / 8 ≤ n
      | _ => ∀ info, L.info e = .ok info → ∀ i < k, i * info.size ≤ n ∧ FitsRead L fuel e (n - i * info.size)
    | .arr k e =>
      ∀ info, L.info e = .ok info → ∀ i < k, i * info.alloc ≤ n ∧ FitsRead L fuel e (n - i * info.alloc)
    | .struct fs packed =>
      ∀ offs, L.fieldOffsets fs packed = .ok offs →
        ∀ p ∈ fs.zip offs, p.2 ≤ n ∧ FitsRead L fuel p.1 (n - p.2)
    | t'@(.int _) | t'@(.float _) | t'@(.ptr _ _) => leafSize t' ≤ n
    | _ => True

private theorem anyPtrFrag_congr (s s' : ByteArray) (o o' n : Nat)
    (h : ∀ j, j < n → s.get! (o + j) = s'.get! (o' + j)) :
    anyPtrFrag s o n = anyPtrFrag s' o' n := by
  induction n generalizing o o' with
  | zero => rfl
  | succ n ih =>
    simp only [anyPtrFrag]
    have h0 := h 0 (by omega); simp at h0
    rw [h0, ih (o + 1) (o' + 1) fun j hj => by
      have := h (j + 1) (by omega)
      rwa [show o + (j + 1) = o + 1 + j by omega, show o' + (j + 1) = o' + 1 + j by omega] at this]

private theorem readF_congr (L : Layout) (d₁ s₁ d₂ s₂ : ByteArray) :
    ∀ (fuel : Nat) (t : Ty) (o₁ o₂ n : Nat),
      (∀ j < n, d₁.get! (o₁ + j) = d₂.get! (o₂ + j) ∧ s₁.get! (o₁ + j) = s₂.get! (o₂ + j)) →
      FitsRead L fuel t n →
      L.readF fuel t d₁ s₁ o₁ = L.readF fuel t d₂ s₂ o₂
  | 0, _, _, _, _, _, _ => rfl
  | fuel + 1, t, o₁, o₂, n, hbyte, hfit => by
    unfold Layout.readF; unfold FitsRead at hfit
    have hshift : ∀ off k, off + k ≤ n → ∀ j < k,
        d₁.get! (o₁ + off + j) = d₂.get! (o₂ + off + j) ∧ s₁.get! (o₁ + off + j) = s₂.get! (o₂ + off + j) :=
      fun off _ hle j hj => by have := hbyte (off + j) (by omega); rwa [← Nat.add_assoc, ← Nat.add_assoc] at this
    have hrange : ∀ (ctor : Array Val → Val) (k : Nat) (e : Ty) (stride : Info → Nat),
        (∀ info, L.info e = .ok info → ∀ i < k, i * stride info ≤ n ∧ FitsRead L fuel e (n - i * stride info)) →
        (do let info ← L.info e; let es ← (Array.range k).mapM fun i => L.readF fuel e d₁ s₁ (o₁ + i * stride info); pure (ctor es)) =
        (do let info ← L.info e; let es ← (Array.range k).mapM fun i => L.readF fuel e d₂ s₂ (o₂ + i * stride info); pure (ctor es)) := by
      intro ctor k e stride hf
      cases hi : L.info e with
      | error _ => rfl
      | ok info =>
        simp only [bind, Except.bind]; congr 1
        exact array_mapM_congr _ _ (Array.range k) fun i hmem =>
          let ⟨hle, hfe⟩ := hf info hi i (by simpa using hmem)
          readF_congr L d₁ s₁ d₂ s₂ fuel e _ _ (n - i * stride info) (hshift _ _ (by omega)) hfe
    cases hrt : L.resolve t with
    | vec k e =>
      rw [hrt] at hfit; dsimp only at hfit ⊢
      cases hre : L.resolve e with
      | int w =>
        rw [hre] at hfit
        cases w with
        | zero => exact hrange Val.vec k e Info.size hfit
        | succ w => cases w with
          | zero =>
            simp only [Nat.zero_add] at hfit ⊢; congr 1; congr 1
            refine Array.ext (by simp) fun i h1 _ => ?_
            have hk : i < k := by simpa using h1
            obtain ⟨hd, hs⟩ := hbyte (i / 8) (by omega); simp [hd, hs]
          | succ _ => exact hrange Val.vec k e Info.size hfit
      | _ => rw [hre] at hfit; exact hrange Val.vec k e Info.size hfit
    | arr k e => rw [hrt] at hfit; exact hrange Val.agg k e Info.alloc hfit
    | struct fs packed =>
      rw [hrt] at hfit; dsimp only at hfit ⊢
      cases ho : L.fieldOffsets fs packed with
      | error _ => rfl
      | ok offs =>
        simp only [bind, Except.bind]; congr 1
        exact list_mapM_congr _ _ (fs.zip offs) fun p hp =>
          let ⟨hle, hfp⟩ := hfit offs ho p hp
          readF_congr L d₁ s₁ d₂ s₂ fuel p.1 _ _ (n - p.2) (hshift _ _ (by omega)) hfp
    | int w =>
      rw [hrt] at hfit; dsimp only at hfit ⊢
      have hp := anyEq_congr s₁ s₂ o₁ o₂ stPoison (leafSize (.int w)) (fun j hj => (hbyte j (by omega)).2)
      have hu := anyEq_congr s₁ s₂ o₁ o₂ stUndef (leafSize (.int w)) (fun j hj => (hbyte j (by omega)).2)
      rw [hp, hu]
      cases anyEq s₂ o₂ stPoison (leafSize (.int w)) <;> cases anyEq s₂ o₂ stUndef (leafSize (.int w)) <;> try simp only [ite_true]
      simp only [Bool.false_eq_true, ite_false, readLeaf]
      have hd : ∀ j < (w + 7) / 8, d₁.get! (o₁ + j) = d₂.get! (o₂ + j) := fun j hj =>
        (hbyte j (by simp [leafSize] at hfit; omega)).1
      by_cases hw64 : w ≤ 64
      · simp only [hw64, ite_true, getLE_congr d₁ d₂ o₁ o₂ _ hd]
      · by_cases hw128 : w ≤ 128
        · have hlo := getLE_congr d₁ d₂ o₁ o₂ 8 fun j hj => hd j (by omega)
          have hhi := getLE_congr d₁ d₂ (o₁ + 8) (o₂ + 8) ((w + 7) / 8 - 8) fun j hj =>
            (hshift 8 ((w + 7) / 8 - 8) (by simp [leafSize] at hfit; omega) j hj).1
          simp only [hw64, hw128, ite_false, ite_true, hlo, hhi]
        · simp only [hw64, hw128, ite_false]
    | float k =>
      rw [hrt] at hfit; dsimp only at hfit ⊢
      have hp := anyEq_congr s₁ s₂ o₁ o₂ stPoison (leafSize (.float k)) (fun j hj => (hbyte j (by omega)).2)
      have hu := anyEq_congr s₁ s₂ o₁ o₂ stUndef (leafSize (.float k)) (fun j hj => (hbyte j (by omega)).2)
      have hd := getLE_congr d₁ d₂ o₁ o₂ (k.bits / 8) fun j hj => (hbyte j (by simp [leafSize] at hfit; omega)).1
      simp only [hp, hu, readLeaf, hd]
    | ptr pt sp =>
      rw [hrt] at hfit; dsimp only at hfit ⊢
      have hfit8 : 8 ≤ n := by simpa [leafSize] using hfit
      have hp := anyEq_congr s₁ s₂ o₁ o₂ stPoison (leafSize (.ptr pt sp)) (fun j hj => (hbyte j (by omega)).2)
      have hu := anyEq_congr s₁ s₂ o₁ o₂ stUndef (leafSize (.ptr pt sp)) (fun j hj => (hbyte j (by omega)).2)
      have hd := getLE_congr d₁ d₂ o₁ o₂ 8 fun j hj => (hbyte j (by omega)).1
      have hpf : ptrFragOk d₁ s₁ o₁ = ptrFragOk d₂ s₂ o₂ := by
        unfold ptrFragOk
        rw [anyPtrFrag_congr s₁ s₂ o₁ o₂ 8 (fun j hj => (hbyte j (by omega)).2), hd,
          allPtrFrag_congr s₁ s₂ o₁ o₂ _ 8 (fun j hj => (hbyte j (by omega)).2)]
      simp only [hp, hu, hpf, readLeaf, hd]
    | void | label | metadata | func _ _ _ | named _ => rfl

theorem decode_congr (L : Layout) (t : Ty) (d₁ s₁ d₂ s₂ : ByteArray) (o₁ o₂ n : Nat)
    (hbyte : ∀ j < n, d₁.get! (o₁ + j) = d₂.get! (o₂ + j) ∧ s₁.get! (o₁ + j) = s₂.get! (o₂ + j))
    (hfit : FitsRead L layoutFuel t n) :
    L.decode t d₁ s₁ o₁ = L.decode t d₂ s₂ o₂ :=
  readF_congr L d₁ s₁ d₂ s₂ layoutFuel t o₁ o₂ n hbyte hfit

/-! ## `EvalOp` and `evalSem` -/

/-- Primitive operations of `evalSem`, mirroring `Eval.POp`. -/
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

/-- Pointer address decoder for `TaintNIFull.Sem.addr`: null (`alloc = 0`) and non-pointers return `none`. -/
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

private def errUnset : R Val := .error (.unsupported "use of a local before its definition")
private def guardUnset (b : Bool) (r : R Val) : R Val := if b then errUnset else r

/-- Deterministic concrete semantics of one `EvalOp`, matching `Eval.step` with `Concrete.ops L ftz`
(and treating scalar integer division by zero as immediate `.divByZero` regardless of dividend). -/
def evalOpDet (L : Layout) (ftz : Bool) (ctx : ThreadCtx) (k : EvalOp) (vs : List Val) : R Val :=
  let ops := Concrete.ops L ftz
  match k, vs with
  | .ibin op fl lane _, [x, y] =>
    if Eval.isDiv op && isZeroInt y then .error .divByZero
    else guardUnset (Eval.isUnset x || Eval.isUnset y) <| match x, y with
      | .int .., .int .. => Concrete.ibin op fl x y
      | _, _ => Eval.lift2 (Eval.ibinLane ops op fl lane) x y
  | .fbin op fl fk _, [x, y] =>
    guardUnset (Eval.isUnset x || Eval.isUnset y) <| match x, y with
      | .flt .., .flt .. => Concrete.fbin ftz op fk x y
      | _, _ => Eval.lift2 (Eval.fbinLane ops op fl fk) x y
  | .fneg fl fk _, [x] =>
    guardUnset (Eval.isUnset x) <| Eval.lift1 (fun v => match v with
      | .poison _ => pure (.poison (.float fk))
      | _ => ops.fneg fl fk (Eval.choose v)) x
  | .icmp pr lane _, [x, y] =>
    guardUnset (Eval.isUnset x || Eval.isUnset y) <| match x, y with
      | .int .., .int .. => Concrete.icmp pr x y
      | _, _ => Eval.lift2 (Eval.icmpLane ops pr lane) x y
  | .fcmp pr fl fk _, [x, y] =>
    guardUnset (Eval.isUnset x || Eval.isUnset y) (Eval.lift2 (Eval.fcmpLane ops pr fl fk) x y)
  | .freeze _, [x] => guardUnset (Eval.isUnset x) (Eval.freezeVal x)
  | .select pz _, [c, t, f] => guardUnset (Eval.isUnset c) (Eval.selectVal c t f pz)
  | .cast op fl src dst pz _, [x] => guardUnset (Eval.isUnset x) (Eval.castVal ops op fl src dst pz x)
  | .gep srcTy _ pz _, b :: is =>
    guardUnset (Eval.isUnset b || is.any Eval.isUnset) <|
      if Eval.isPoison b || is.any Eval.isPoison then pure pz
      else match b with
        | .undef _ =>
          if is.any Eval.hasPoison then Concrete.gep L srcTy b (is.toArray.map Eval.choose)
          else pure (Eval.undefOf pz)
        | _ => Concrete.gep L srcTy b (is.toArray.map Eval.choose)
  | .extractelement pz _, [v, iv] => match v with
    | .vec es => match iv with
      | .poison _ => pure pz
      | _ => match Eval.indexOf iv with
        | some idx => pure (es.getD idx pz)
        | none => .error (.unsupported "extractelement index")
    | _ => .error (.unsupported "extractelement of a non-vector")
  | .insertelement pz _, [v, e, iv] =>
    guardUnset (Eval.isUnset v || Eval.isUnset e || Eval.isUnset iv) <| match v with
      | .vec es => match iv with
        | .poison _ => pure pz
        | _ => match Eval.indexOf iv with
          | some idx => pure (if idx < es.size then .vec (es.set! idx e) else pz)
          | none => .error (.unsupported "insertelement index")
      | _ => .error (.unsupported "insertelement into a non-vector")
  | .shufflevector mask ud _, [.vec as, .vec bs] => match Eval.shuffleVal as bs mask ud with
    | some v => pure v
    | none => .error (.unsupported "shufflevector mask out of range")
  | .shufflevector .., _ => .error (.unsupported "shufflevector of non-vectors")
  | .extractvalue idx _, [a] => Eval.extractVal a idx
  | .insertvalue idx _, [a, e] => guardUnset (Eval.isUnset a || Eval.isUnset e) (Eval.insertVal a idx e)
  | .ext name rty _, vs =>
    guardUnset (vs.any Eval.isUnset) <|
      let ud := !name.startsWith "air.simdgroup_matrix" && vs.any Eval.hasUndef
      match Concrete.call L ftz ctx name rty (if ud then vs.toArray.map Eval.choose else vs.toArray) {} with
      | .ok (some v, _) => pure v
      | .ok (none, _) => .error (.unsupported s!"void ext call @{name}")
      | .error f => .error f
  | .decode ty n, [raw] => match unpackBytes L n raw with
    | some (d, s) => L.decode ty d s 0
    | none => .error (.unsupported "decode: malformed byte buffer")
  | .encode ty n, [v] =>
    guardUnset (Eval.isUnset v) <| match L.encode ty v n with
      | .ok (d, s) => pure (decBytes L n ((List.range n).map fun i => (d.get! i, s.get! i)))
      | .error f => .error f
  | .fault f, _ => .error f
  | .condbr, _ => .error (.unsupported "condbr used as op")
  | .switch _, _ => .error (.unsupported "switch used as op")
  | _, _ => .error (.unsupported "op arity")

/-- Operations whose result is left to the oracle (`.ok none`). -/
def isUndet (k : EvalOp) (vs : List Val) : Bool :=
  match k with
  | .ibin _ _ _ ap | .fbin _ _ _ ap | .fneg _ _ ap | .icmp _ _ ap | .fcmp _ _ _ ap =>
    ap || vs.any Eval.hasUndef
  | .freeze ap => ap || vs.any Eval.hasPoisonOrUndef
  | .select _ ap | .gep _ _ _ ap | .shufflevector _ _ ap | .extractvalue _ ap | .insertvalue _ ap => ap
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
  sem k vs := match evalOpDet L ftz ctx k vs with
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
  | agg es => obtain ⟨_, heq⟩ := Eval.undefOf_agg es; rw [heq]; rfl
  | _ => rfl

private theorem gep1_allocOf {L : Layout} {src : Ty} {b : Val} {idx : Array Val} {v : Val}
    (h : Concrete.gep1 L src b idx = .ok v) :
    (evalAddr b).map Prod.fst = (evalAddr v).map Prod.fst := by
  unfold Concrete.gep1 at h
  cases b with
  | ptr as p =>
    simp only [bind, Except.bind] at h; split at h; · cases h
    split at h; · cases h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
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
    · simp only [bind, Except.bind, pure, Except.pure] at h; split at h; · cases h
      simp only [Except.ok.injEq] at h; subst h; exact .inl rfl

private theorem pcast_addrspacecast_ok {dst : Ty} {x v : Val}
    (h : Concrete.pcast .addrspacecast (Eval.laneOf dst) x = .ok v) :
    ∃ as p as', x = .ptr as p ∧ v = .ptr as' p := by
  cases x with
  | ptr as p =>
    cases hld : Eval.laneOf dst <;> simp [Concrete.pcast, Concrete.unsup, hld, pure, Except.pure] at h
    exact ⟨as, p, _, rfl, h.symm⟩
  | _ => cases hld : Eval.laneOf dst <;> simp [Concrete.pcast, Concrete.unsup, hld] at h

private theorem addrspacecast_allocOf {dst : Ty} {x v : Val}
    (h : Eval.lift1 (fun u => match u with
      | .poison _ => pure (.poison (Eval.laneOf dst))
      | _ => Concrete.pcast .addrspacecast (Eval.laneOf dst) (Eval.choose u)) x = .ok v) :
    (evalAddr v).map Prod.fst = none ∨ (evalAddr x).map Prod.fst = (evalAddr v).map Prod.fst := by
  cases x with
  | vec es =>
    simp only [Eval.lift1, Functor.map, Except.map] at h
    split at h; · cases h
    cases h; exact .inl rfl
  | poison _ => simp only [Eval.lift1, pure, Except.pure, Except.ok.injEq] at h; cases h; exact .inl rfl
  | undef t =>
    simp only [Eval.lift1, Eval.choose] at h
    obtain ⟨_, _, _, h1, rfl⟩ := pcast_addrspacecast_ok h
    cases t with
    | ptr _ _ => simp only [Eval.zeroLeaf, Option.getD_some, Val.ptr.injEq] at h1; rcases h1 with ⟨_, rfl⟩; exact .inl (by simp [evalAddr, Ptr.null])
    | int _ => simp only [Eval.zeroLeaf] at h1; split at h1 <;> (try split at h1) <;> simp at h1
    | _ => simp [Eval.zeroLeaf] at h1
  | ptr _ _ =>
    simp only [Eval.lift1, Eval.choose] at h
    obtain ⟨_, _, _, h1, rfl⟩ := pcast_addrspacecast_ok h; cases h1; exact .inr (by simp [evalAddr])
  | agg es =>
    obtain ⟨_, heq⟩ := Eval.choose_agg es; simp only [Eval.lift1, heq] at h
    obtain ⟨_, _, _, h1, _⟩ := pcast_addrspacecast_ok h; cases h1
  | _ =>
    simp only [Eval.lift1, Eval.choose] at h
    obtain ⟨_, _, _, h1, _⟩ := pcast_addrspacecast_ok h; cases h1

/-- `evalSem` satisfies `TaintNIFull.SemOK`. -/
theorem evalSem_ok (L : Layout) (ftz : Bool) (ctx : ThreadCtx) (sizes : Nat → Int) :
    TaintNIFull.SemOK (evalSem L ftz ctx sizes) where
  enc_len := encBytes_length L
  prov_sound := by
    intro k is vs r hp hs
    simp only [evalSem] at hp hs
    have hdet_of : ∀ (hu : isUndet k vs = false), ∃ v, evalOpDet L ftz ctx k vs = .ok v ∧ r = some v := fun hu => by
      cases hdet : evalOpDet L ftz ctx k vs with
      | error _ => rw [hdet] at hs; cases hs
      | ok v => rw [hdet, hu] at hs; simp only [Bool.false_eq_true, ite_false, Except.ok.injEq] at hs; exact ⟨v, rfl, hs.symm⟩
    cases k with
    | gep srcTy fl pz ap =>
      simp only [evalProv] at hp; split at hp
      · next hc =>
        simp only [Option.some.injEq] at hp; subst hp
        simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at hc
        obtain ⟨rfl, hpz⟩ := hc; obtain ⟨v, hdet, rfl⟩ := hdet_of rfl; refine ⟨v, rfl, ?_⟩
        cases vs with
        | nil => simp [evalOpDet] at hdet
        | cons b rest =>
          simp only [evalOpDet, guardUnset, errUnset] at hdet
          split at hdet; · cases hdet
          split at hdet
          · simp only [pure, Except.pure, Except.ok.injEq] at hdet; subst hdet
            exact .inl (by simp [TaintNIFull.Sem.allocOf, evalSem, hpz])
          · cases b with
            | undef _ =>
              dsimp only at hdet; split at hdet
              · exact (gep_allocOf hdet).imp (by simp [TaintNIFull.Sem.allocOf, evalSem]) (fun h => ⟨0, by simp, _, rfl, h⟩)
              · simp only [pure, Except.pure, Except.ok.injEq] at hdet; subst hdet
                exact .inl (by simp [TaintNIFull.Sem.allocOf, evalSem, evalAddr_undefOf_none hpz])
            | _ =>
              dsimp only at hdet
              exact (gep_allocOf hdet).imp (by simp [TaintNIFull.Sem.allocOf, evalSem]) (fun h => ⟨0, by simp, _, rfl, h⟩)
      · cases hp
    | cast op fl src dst pz ap =>
      simp only [evalProv] at hp; split at hp
      · next hc =>
        simp only [Option.some.injEq] at hp; subst hp
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
        obtain ⟨rfl, hpc⟩ := hc; obtain ⟨v, hdet, rfl⟩ := hdet_of (by simp [isUndet, hpc]); refine ⟨v, rfl, ?_⟩
        match vs with
        | [x] =>
          simp only [evalOpDet, guardUnset, errUnset] at hdet; split at hdet; · cases hdet
          cases op with
          | bitcast =>
            have hpc' : Eval.isPtrTy src = true ∧ Eval.isPtrTy dst = true := by simpa [isPtrCast] using hpc
            simp only [Eval.castVal, hpc'.1, hpc'.2, Bool.and_true, ite_true, pure, Except.pure, Except.ok.injEq] at hdet
            subst hdet; exact .inr ⟨0, by simp, x, rfl, rfl⟩
          | addrspacecast =>
            simp only [Eval.castVal, Concrete.ops] at hdet
            exact (addrspacecast_allocOf hdet).imp id (fun h => ⟨0, by simp, x, rfl, h⟩)
          | _ => simp [isPtrCast] at hpc
        | [] | _ :: _ :: _ => simp [evalOpDet] at hdet
      · cases hp
    | select pz ap =>
      simp only [evalProv] at hp; split at hp
      · next hc =>
        simp only [Option.some.injEq] at hp; subst hp
        simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at hc
        obtain ⟨rfl, hpz⟩ := hc; obtain ⟨v, hdet, rfl⟩ := hdet_of rfl; refine ⟨v, rfl, ?_⟩
        match vs with
        | [c, t, f] =>
          simp only [evalOpDet, guardUnset, errUnset] at hdet; split at hdet; · cases hdet
          unfold Eval.selectVal at hdet
          cases c with
          | int _ b =>
            simp only [pure, Except.pure, Except.ok.injEq] at hdet; subst hdet
            split; · exact .inr ⟨1, by simp, t, rfl, rfl⟩
            · exact .inr ⟨2, by simp, f, rfl, rfl⟩
          | poison _ =>
            simp only [pure, Except.pure, Except.ok.injEq] at hdet; subst hdet
            exact .inl (by simp [TaintNIFull.Sem.allocOf, evalSem, hpz])
          | undef _ =>
            simp only [pure, Except.pure, Except.ok.injEq] at hdet; subst hdet
            exact .inr ⟨2, by simp, f, rfl, rfl⟩
          | vec _ =>
            cases t <;> cases f <;> simp only at hdet
            all_goals first
              | cases hdet
              | (split at hdet
                 · simp only [Functor.map, Except.map] at hdet; split at hdet; · cases hdet
                   cases hdet; exact .inl rfl
                 · cases hdet)
          | _ => cases hdet
        | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp [evalOpDet] at hdet
      · cases hp
    | _ => simp [evalProv] at hp

/-! ## `evalDeps`: fault operand dependencies -/

private theorem binS_divByZero_zero {op : BinOp} {fl : IntSpec.IntFlags} {w : Nat} {a b : UInt64}
    (h : Int.V.binS op fl w a b = .error .divByZero) : b = 0 := by
  cases op <;> simp only [Int.V.binS, Int.udiv, Int.urem, Int.sdiv, Int.srem, Int.add, Int.sub,
    Int.mul, Int.shl, Int.lshr, Int.ashr, Int.and, Int.or, Int.xor] at h <;>
    repeat' (first | assumption | cases h | split at h)

private theorem concrete_ibin_divByZero {op : BinOp} {fl : Flags} {x : Val} {w : Nat} {b : UInt64}
    (h : Concrete.ibin op fl x (.int w b) = .error .divByZero) : isZeroInt (.int w b) = true := by
  unfold Concrete.ibin at h
  cases x with
  | int w' a =>
    simp only at h; split at h
    · next hc =>
      obtain ⟨rfl, hok⟩ := by simpa [Bool.and_eq_true, beq_iff_eq] using hc
      have hb := binS_divByZero_zero h; subst hb; simp [isZeroInt, hok]
    · simp [Concrete.unsup] at h
  | _ => simp [Concrete.unsup] at h

private theorem ibin_divByZero_zero {L : Layout} {ftz : Bool} {ctx : ThreadCtx}
    {op : BinOp} {fl : Flags} {lane : Ty} {ap : Bool} {x : Val} {w : Nat} {b : UInt64}
    (hd : Eval.isDiv op = true) (hok : Concrete.okW w = true)
    (h : evalOpDet L ftz ctx (.ibin op fl lane ap) [x, .int w b] = .error .divByZero) :
    isZeroInt (.int w b) = true := by
  simp only [evalOpDet, guardUnset, errUnset, hd, Bool.true_and] at h
  split at h; · assumption
  rename_i hnz
  have hbne : b ≠ 0 := fun hb0 => hnz (by subst hb0; simp [isZeroInt, hok])
  split at h; · cases h
  cases x with
  | int _ _ => exact concrete_ibin_divByZero h
  | vec _ => simp [Eval.lift2, throw, throwThe, MonadExceptOf.throw] at h
  | poison _ =>
    unfold Eval.lift2 Eval.ibinLane at h; dsimp only at h
    split at h
    · contradiction
    · contradiction
    · rename_i _ h2; injection h2 with _ h0; exact absurd h0 hbne
    · contradiction
    · simp [pure, Except.pure] at h
    · rename_i hnp _ _ _ _; exact absurd rfl (hnp _)
  | _ => simp only [Eval.lift2, Eval.ibinLane, Concrete.ops] at h; exact concrete_ibin_divByZero h

/-- Fault dependencies of `evalSem`. -/
def evalDeps (L : Layout) (ftz : Bool) (ctx : ThreadCtx) (sizes : Nat → Int) :
    MonitorSound.Deps (evalSem L ftz ctx sizes) where
  dep k vs f := match k, vs, f with
    | .ibin op _ _ _, [_, .int w _], .divByZero => if Eval.isDiv op && Concrete.okW w then [1] else [0, 1]
    | .ibin _ _ _ _, [_, _], .divOverflow => [0, 1]
    | _, vs, _ => List.range vs.length
  sound := by
    intro k vs ws f hsem hlen hdep
    have hdet : evalOpDet L ftz ctx k vs = .error f := by
      simp only [evalSem] at hsem
      cases h : evalOpDet L ftz ctx k vs with
      | error e => rw [h] at hsem; cases hsem; rfl
      | ok v => rw [h] at hsem; cases hu : isUndet k vs <;> simp [hu] at hsem
    have hfull (heq : ∀ i < vs.length, vs[i]? = ws[i]?) : (evalSem L ftz ctx sizes).sem k ws = .error f := by
      have hvw : vs = ws := List.ext_getElem? fun i =>
        if hi : i < vs.length then heq i hi
        else by rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
      rwa [← hvw]
    have hpair {a b : Val} (h : ∀ i, i ∈ [0, 1] → ([a, b] : List Val)[i]? = ws[i]?) :
        ∀ i < ([a, b] : List Val).length, ([a, b] : List Val)[i]? = ws[i]? := fun i hi =>
      h i (by simp only [List.length_cons, List.length_nil] at hi; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
    cases k with
    | ibin op fl lane ap =>
      match vs with
      | [x, y] =>
        cases y with
        | int w b =>
          cases f with
          | divByZero =>
            cases hd : (Eval.isDiv op && Concrete.okW w) with
            | true =>
              obtain ⟨hdiv, hok⟩ := Bool.and_eq_true _ _ |>.mp hd
              match ws with
              | [_, y'] =>
                have hy : some (.int w b) = some y' := hdep 1 (by simp [hd])
                cases hy; simp [evalSem, evalOpDet, hdiv, ibin_divByZero_zero hdiv hok hdet]
              | [] | [_] | _ :: _ :: _ :: _ => simp at hlen
            | false => exact hfull (hpair fun i hi => hdep i (by simpa [hd] using hi))
          | divOverflow => exact hfull (hpair hdep)
          | _ => exact hfull fun i hi => hdep i (List.mem_range.2 hi)
        | _ =>
          cases f with
          | divOverflow => exact hfull (hpair hdep)
          | _ => exact hfull fun i hi => hdep i (List.mem_range.2 hi)
      | [] | [_] | _ :: _ :: _ :: _ => exact hfull fun i hi => hdep i (by simpa using List.mem_range.2 hi)
    | _ => exact hfull fun i hi => hdep i (List.mem_range.2 hi)

/-! ## `regions_ok`: `IR.CFG.regions` satisfies `TaintNIFull.RegionsOK` -/

/-- CFG successor graph of a `TaintNIFull.Prog`. -/
def progGraph {K : Type} (P : TaintNIFull.Prog K) : IR.CFG.Graph := (P.map fun b => b.term.succ.toArray).toArray

/-- CFG exit-block flags of a `TaintNIFull.Prog`. -/
def progExits {K : Type} (P : TaintNIFull.Prog K) : Array Bool := (P.map fun b => b.term.exits).toArray

/-- Region table built from `IR.CFG.regions`. -/
def progRg {K : Type} (P : TaintNIFull.Prog K) : Nat → (Nat → Bool) × Option Nat :=
  let rs := IR.CFG.regions (progGraph P) (progExits P)
  fun bb => match rs[bb]? with
    | some (r, J) =>
      let inR := fun x => r[x]?.getD false
      if IR.CFG.closedB P.length P.succ P.exits bb inR J then (inR, J) else (fun _ => true, none)
    | none => (fun _ => true, none)

/-- Static tables combining `progRg P` with a root table restricted to defined registers. -/
def tabsOf {K : Type} (P : TaintNIFull.Prog K) (rt : Nat → Option (List Nat)) : TaintNIFull.Tabs where
  rg := progRg P
  rt := fun r => if P.defs.contains r then rt r else none

/-- Every region returned by `progRg` is closed. -/
theorem regions_ok {K : Type} (P : TaintNIFull.Prog K) (rt : Nat → Option (List Nat)) :
    TaintNIFull.RegionsOK P (tabsOf P rt) := by
  intro bb
  have hge : ∀ x, P.length ≤ x → P.succ x = [] ∧ P.exits x = false := fun x hx => by
    simp [TaintNIFull.Prog.succ, TaintNIFull.Prog.exits, List.getElem?_eq_none hx]
  simp only [tabsOf, progRg]; split
  · split
    · next hc => exact (IR.CFG.closedB_iff hge).1 hc
    · exact IR.CFG.trivial_closed P.succ P.exits bb
  · exact IR.CFG.trivial_closed P.succ P.exits bb

/-! ## `rootsOKB` and `rootsOKB_iff`: decidable root-table verification -/

/-- Decidable check that `rt` is a sound root table (`TaintNIFull.RootsOK`) for `P` under `S`. -/
def rootsOKB {V B K F : Type} (S : TaintNIFull.Sem V B K F) (P : TaintNIFull.Prog K)
    (rt : Nat → Option (List Nat)) : Bool :=
  let defs := P.defs
  let ro := TaintNIFull.rootsOf P (tabsOf P rt)
  let baseOK := defs.all fun r => (rt r).all fun Rs => Rs.all fun x => !defs.contains x
  let opOK := P.all fun bk => bk.body.all fun
    | .op d k args => (ro d).all fun Rs => (S.prov k).any fun is => is.all fun j =>
        (args[j]?).any fun a => (ro a).any fun Ra => Ra.all fun x => Rs.contains x
    | _ => true
  let loadOK := P.all fun bk => bk.body.all fun
    | .load d _ _ => (ro d).isNone
    | _ => true
  let phiOK := P.all fun bk => bk.phis.all fun (d, inc) => (ro d).all fun Rs =>
    inc.all fun e => (ro e.2).any fun Ra => Ra.all fun x => Rs.contains x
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
      simp only [tabsOf] at hrt; split at hrt
      · next hmem =>
        have hb := hbase r (by simpa [List.contains_eq_mem] using hmem)
        simp only [option_all_eq_true, List.all_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hb
        exact hb Rs hrt x hx
      · cases hrt
    · intro b bk i d k args Rs hB hI hRs
      have h1 := hop bk (List.mem_of_getElem? hB) (.op d k args) (List.mem_of_getElem? hI)
      simp only [option_all_eq_true, option_any_eq_true, List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h1
      obtain ⟨is, hprov, his⟩ := h1 Rs hRs
      exact ⟨is, hprov, fun j hj => let ⟨a, ha, Ra, hRa, hsub⟩ := his j hj; ⟨a, Ra, ha, hRa, hsub⟩⟩
    · intro b bk i d a n hB hI
      have h1 := hload bk (List.mem_of_getElem? hB) (.load d a n) (List.mem_of_getElem? hI)
      simpa [Option.isNone_iff_eq_none] using h1
    · intro b bk d inc Rs hB hp hRs e he
      have h1 := hphi bk (List.mem_of_getElem? hB) (d, inc) hp
      simp only [option_all_eq_true, option_any_eq_true, List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h1
      exact h1 Rs hRs e he
  · intro hR
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · intro r hr
      simp only [option_all_eq_true, List.all_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
      exact fun Rs hrt x hx => hR.base r Rs (by simp [tabsOf, List.contains_eq_mem, hr, hrt]) x hx
    · intro bk hbk ins hins
      cases ins with
      | op d k args =>
        simp only [option_all_eq_true, option_any_eq_true, List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq]
        intro Rs hRs
        obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hbk
        obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hins
        obtain ⟨is, hp, hargs⟩ := hR.op b P[b] i d k args Rs (List.getElem?_eq_getElem hb)
          (by rw [List.getElem?_eq_getElem hi, heq]) hRs
        exact ⟨is, hp, fun j hj => let ⟨a, Ra, ha, hRa, hsub⟩ := hargs j hj; ⟨a, ha, Ra, hRa, hsub⟩⟩
      | _ => rfl
    · intro bk hbk ins hins
      cases ins with
      | load d a n =>
        obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hbk
        obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hins
        simp [hR.load b P[b] i d a n (List.getElem?_eq_getElem hb) (by rw [List.getElem?_eq_getElem hi, heq])]
      | _ => rfl
    · intro bk hbk ⟨d, inc⟩ hphi
      simp only [option_all_eq_true, option_any_eq_true, List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq]
      intro Rs hRs e he
      obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hbk
      exact hR.phi b P[b] d inc Rs (List.getElem?_eq_getElem hb) hphi hRs e he

/-! ## Concrete evaluator simulation (`eval_step_sim` and `eval_run_reach`) -/

/-- Allocation size table extracted from a private memory `pm`. -/
def privSizes (pm : Concrete.Priv) (α : Nat) : Int :=
  if pm.base ≤ α ∧ α < pm.base + pm.mem.allocs.size then
    let a := pm.mem.allocs[α - pm.base]!
    if a.live then (a.size : Int) else -1
  else -1

/-- Concrete oracle supplying `Concrete.ops`'s deterministic value whenever `evalSem` leaves an op undetermined. -/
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

/-- Shared pure-op correspondence clause using `IR.EvalDomain.ListRel`. -/
private def OpMatch (nregs : Nat) (consts : Nat → Option Val) (loc : Nat → Nat × Nat)
    (bk : TaintNIFull.Blk EvalOp) (b i pc dst : Nat) (k : EvalOp) (os : List Eval.Opnd) : Prop :=
  dst < nregs ∧ loc (pc + 1) = (b, i + 1) ∧
  ∃ rs, IR.EvalDomain.ListRel (OpndReg nregs consts) os rs ∧ bk.body[i]? = some (.op dst k rs)

/-- Instruction-level correspondence between one `Eval.PI` at `pc` and one or two instructions
of `P` at `loc pc = (b, i)` (for the single-function, no-call, no-alloca, no-sync fragment). -/
def InstrSim (L : Layout) (P : TaintNIFull.Prog EvalOp) (loc : Nat → Nat × Nat)
    (nregs tmp : Nat) (consts : Nat → Option Val) (pc : Nat) (ins : Eval.PI) : Prop :=
  let (b, i) := loc pc
  let ap := ins.note &&& Eval.noteApprox != 0
  ∃ bk, P[b]? = some bk ∧
  match ins.op with
  | .ibin op fl lane x y => OpMatch nregs consts loc bk b i pc ins.dst (.ibin op fl lane ap) [x, y]
  | .fbin op fl fk x y => OpMatch nregs consts loc bk b i pc ins.dst (.fbin op fl fk ap) [x, y]
  | .fneg fl fk x => OpMatch nregs consts loc bk b i pc ins.dst (.fneg fl fk ap) [x]
  | .icmp pr lane x y => OpMatch nregs consts loc bk b i pc ins.dst (.icmp pr lane ap) [x, y]
  | .fcmp pr fl fk x y => OpMatch nregs consts loc bk b i pc ins.dst (.fcmp pr fl fk ap) [x, y]
  | .freeze x => OpMatch nregs consts loc bk b i pc ins.dst (.freeze ap) [x]
  | .select c t e pz => OpMatch nregs consts loc bk b i pc ins.dst (.select pz ap) [c, t, e]
  | .cast op fl src dst x pz => OpMatch nregs consts loc bk b i pc ins.dst (.cast op fl src dst pz ap) [x]
  | .gep srcTy fl base idx pz => OpMatch nregs consts loc bk b i pc ins.dst (.gep srcTy fl pz ap) (base :: idx.toList)
  | .extractelement v ix pz => OpMatch nregs consts loc bk b i pc ins.dst (.extractelement pz ap) [v, ix]
  | .insertelement v e ix pz => OpMatch nregs consts loc bk b i pc ins.dst (.insertelement pz ap) [v, e, ix]
  | .shufflevector x y mask ud => OpMatch nregs consts loc bk b i pc ins.dst (.shufflevector mask ud ap) [x, y]
  | .extractvalue x idx => OpMatch nregs consts loc bk b i pc ins.dst (.extractvalue idx ap) [x]
  | .insertvalue x e idx => OpMatch nregs consts loc bk b i pc ins.dst (.insertvalue idx ap) [x, e]
  | .load ty a _ =>
    ins.dst < nregs ∧ loc (pc + 1) = (b, i + 2) ∧
    ∃ ra info, OpndReg nregs consts a ra ∧ L.info ty = .ok info ∧ FitsRead L layoutFuel ty info.size ∧
      bk.body[i]? = some (.load tmp ra info.size) ∧ bk.body[i + 1]? = some (.op ins.dst (.decode ty info.size) [tmp])
  | .store ty v a _ =>
    loc (pc + 1) = (b, i + 2) ∧
    ∃ rv ra info, OpndReg nregs consts v rv ∧ OpndReg nregs consts a ra ∧ L.info ty = .ok info ∧
      bk.body[i]? = some (.op tmp (.encode ty info.size) [rv]) ∧ bk.body[i + 1]? = some (.store ra tmp info.size)
  | .br e => bk.body[i]? = none ∧ ∃ t, bk.term = .br t ∧ EdgeMatch P loc nregs consts b e t
  | .condbr c te fe =>
    bk.body[i]? = none ∧ ∃ rc tt tf, OpndReg nregs consts c rc ∧ bk.term = .cond rc .condbr [tt, tf] ∧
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

/-- Configuration correspondence between a single-function `Eval.Thread` + `Priv` and a `TaintNIFull.Cf`. -/
structure SimCfg (pm0 : Concrete.Priv) (fi nregs tmp : Nat) (loc : Nat → Nat × Nat)
    (consts : Nat → Option Val) (t : Eval.Thread) (pm : Concrete.Priv)
    (c : TaintNIFull.Cf Val (UInt8 × UInt8)) : Prop where
  fn_eq : t.fn = fi
  stack_nil : t.stack = []
  allocs_nil : t.allocs = []
  loc_eq : loc t.pc = (c.b, c.i)
  state : SimState pm0 nregs tmp consts t.regs pm c.s

/-- Scalar division by zero has a well-typed non-poison dividend. -/
def DivTyped (op : Eval.POp) (regs : Array Val) : Prop :=
  match op with
  | .ibin bop _ _ a b =>
    Eval.isDiv bop = true → ∀ w, Eval.fetch regs b = .int w 0 → Concrete.okW w = true →
      (∃ x, Eval.fetch regs a = .int w x) ∨ Eval.fetch regs a = .undef (.int w)
  | _ => True

/-- A return value (if any) is defined. -/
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
    StepOK p t ∧ match Eval.step (Concrete.ops L ftz) p (fun _ _ _ _ => ()) t pm () with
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
  rcases h12 with h | ⟨_, h1, h2⟩
  · exact .next h hr
  · exact .next h1 (.next h2 hr)

theorem fault12_reach {V B K F : Type} {S : TaintNIFull.Sem V B K F} {P : TaintNIFull.Prog K}
    {orc : Nat → Nat → List V → V} {c : TaintNIFull.Cf V B} (hf : Fault12 S P orc c) :
    ∃ b i f, TaintNIFull.Reach S P orc c (.fault b i f) := by
  rcases hf with ⟨b, i, f, h⟩ | ⟨_, b, i, f, h1, h2⟩
  · exact ⟨b, i, f, .fault h⟩
  · exact ⟨b, i, f, .next h1 (.fault h2)⟩

/-! ### Helper lemmas for simulation -/

section SimHelpers
variable {α : Type} {L : Layout} {ftz : Bool} {pm0 pm : Concrete.Priv} {fi nregs tmp : Nat}
  {consts : Nat → Option Val} {regs : Array Val} {s : TaintNIFull.St Val (UInt8 × UInt8)}
  {f : Eval.PFn} {P : TaintNIFull.Prog EvalOp} {loc : Nat → Nat × Nat}

private theorem simState_opnd (hs : SimState pm0 nregs tmp consts regs pm s) {o : Eval.Opnd} {r : Nat}
    (ho : OpndReg nregs consts o r) : s.reg r = Eval.fetch regs o := by
  cases o with
  | reg i => obtain ⟨rfl, hi⟩ := ho; exact hs.reg_eq r hi
  | const v => exact hs.const_eq r v ho

private theorem simState_opnds (hs : SimState pm0 nregs tmp consts regs pm s) :
    ∀ {os : List Eval.Opnd} {rs : List Nat},
      IR.EvalDomain.ListRel (OpndReg nregs consts) os rs →
      rs.map s.reg = os.map (Eval.fetch regs)
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨h1, htl⟩ => by simp only [List.map_cons, simState_opnd hs h1, simState_opnds hs htl]
  | [], _ :: _, h | _ :: _, [], h => False.elim h

private theorem simState_setReg (hs : SimState pm0 nregs tmp consts regs pm s) {d : Nat} (hd : d < nregs) (v : Val) :
    SimState pm0 nregs tmp consts (regs.setIfInBounds d v) pm (s.setReg d v) where
  regs_size := by simp [hs.regs_size]
  tmp_ge := hs.tmp_ge
  consts_disj := hs.consts_disj
  reg_eq := fun r hr => by
    simp only [TaintNIFull.St.setReg, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds, hs.regs_size]
    by_cases hrd : r = d
    · subst hrd; simp [hd]
    · simp only [hrd, ite_false, Ne.symm hrd]; simpa [Array.getD_eq_getD_getElem?] using hs.reg_eq r hr
  const_eq := fun r c hc => by
    have hge := (hs.consts_disj r c hc).1
    simp [TaintNIFull.St.setReg, show r ≠ d by omega, hs.const_eq r c hc]
  shape := hs.shape
  mem_eq := hs.mem_eq

private theorem simState_setTmp (hs : SimState pm0 nregs tmp consts regs pm s) (v : Val) :
    SimState pm0 nregs tmp consts regs pm (s.setReg tmp v) where
  regs_size := hs.regs_size
  tmp_ge := hs.tmp_ge
  consts_disj := hs.consts_disj
  reg_eq := fun r hr => by have := hs.tmp_ge; simp [TaintNIFull.St.setReg, show r ≠ tmp by omega, hs.reg_eq r hr]
  const_eq := fun r c hc => by simp [TaintNIFull.St.setReg, (hs.consts_disj r c hc).2, hs.const_eq r c hc]
  shape := hs.shape
  mem_eq := hs.mem_eq

private theorem simState_writeAll {regs0 : Array Val} {s0 : TaintNIFull.St Val (UInt8 × UInt8)}
    (hs0 : SimState pm0 nregs tmp consts regs0 pm s0) :
    ∀ {es : List (Nat × Eval.Opnd)} {ms : List (Nat × Nat)}
      {regs : Array Val} {s : TaintNIFull.St Val (UInt8 × UInt8)},
      SimState pm0 nregs tmp consts regs pm s → MovesMatch nregs consts es ms →
      SimState pm0 nregs tmp consts
        (Eval.writeAll regs (es.map fun ds => (ds.1, Eval.fetch regs0 ds.2))) pm
        (s.setRegs (ms.map fun m => (m.1, s0.reg m.2)))
  | [], [], _, _, hs, _ => hs
  | (_, _) :: _, (_, _) :: _, _, _, hs, ⟨rfl, hlt, ho, hrest⟩ => by
    simp only [List.map_cons, Eval.writeAll, List.foldl_cons, TaintNIFull.St.setRegs, simState_opnd hs0 ho]
    exact simState_writeAll hs0 (simState_setReg hs hlt _) hrest

private theorem simState_applyMoves (hs : SimState pm0 nregs tmp consts regs pm s)
    {es : List (Nat × Eval.Opnd)} {ms : List (Nat × Nat)} (hm : MovesMatch nregs consts es ms) :
    SimState pm0 nregs tmp consts (Eval.applyMoves regs es) pm (s.setRegs (ms.map fun m => (m.1, s.reg m.2))) :=
  Eval.applyMoves_eq regs es ▸ simState_writeAll hs hs hm

private theorem memShape_privSizes (h : MemShape pm0 pm) : privSizes pm = privSizes pm0 := by
  funext α; obtain ⟨_, hbase, hsz, hall⟩ := h
  unfold privSizes; rw [hbase, hsz]
  by_cases hc : pm0.base ≤ α ∧ α < pm0.base + pm0.mem.allocs.size
  · simp only [hc]
    have hlt : α - pm0.base < pm0.mem.allocs.size := by omega
    have hlt' : α - pm0.base < pm.mem.allocs.size := by omega
    have hk := hall (α - pm0.base)
    rw [Array.getElem?_eq_getElem hlt', Array.getElem?_eq_getElem hlt] at hk
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hk
    simp only [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt',
      Array.getElem?_eq_getElem hlt, Option.getD_some, hk.1, hk.2]
  · simp only [hc, ite_false]

private theorem priv_loc_ok {p q : Ptr} {a : Alloc}
    (hloc : pm.loc p = .ok q) (hget : pm.mem.get? q.alloc = some a) :
    ∃ (hk : q.alloc - firstId < pm.mem.allocs.size),
      p.alloc = pm.base + (q.alloc - firstId) ∧ p.off = q.off ∧
      pm.mem.allocs[q.alloc - firstId]? = some a ∧ pm.mem.allocs[q.alloc - firstId]! = a ∧
      pm.mem.allocs[q.alloc - firstId] = a := by
  unfold Concrete.Priv.loc at hloc
  split at hloc
  · simp only [pure, Except.pure, Except.ok.injEq] at hloc; subst hloc; have := (get?_some hget).1; omega
  · split at hloc
    · simp only [pure, Except.pure, Except.ok.injEq] at hloc; subst hloc
      have hk : p.alloc - pm.base + firstId - firstId < pm.mem.allocs.size := by rw [Nat.add_sub_cancel]; omega
      have hga : pm.mem.allocs[p.alloc - pm.base + firstId - firstId]? = some a := by
        simpa [Nat.add_sub_cancel] using (get?_some hget).2
      have hge : pm.mem.allocs[p.alloc - pm.base + firstId - firstId] = a :=
        Option.some.inj (Array.getElem?_eq_getElem hk ▸ hga)
      have hsub : p.alloc - pm.base + firstId - firstId = p.alloc - pm.base := Nat.add_sub_cancel _ _
      exact ⟨hk, by dsimp only; omega, rfl, hga, getElem!_of_getElem? hga, hge⟩
    · simp [Concrete.unsup] at hloc

private theorem address_ok {v u : Val} (h : Eval.address v = .ok u) :
    ∃ as p, v = .ptr as p ∧ u = .ptr as p := by
  cases v with
  | ptr as p => simp only [Eval.address, pure, Except.pure, Except.ok.injEq] at h; exact ⟨as, p, rfl, h.symm⟩
  | poison _ => simp [Eval.address, Eval.isUnset, throw, throwThe, MonadExceptOf.throw] at h
  | undef t => cases hu : Eval.isUnset (.undef t) <;> simp [Eval.address, hu, throw, throwThe, MonadExceptOf.throw] at h
  | _ => simp [Eval.address] at h

private theorem priv_access_iff {ctx : ThreadCtx} (hsh : MemShape pm0 pm) (v : Val) (n : Nat) (w : Bool) :
    (∃ as p q k o, Eval.address v = .ok (.ptr as p) ∧ pm.loc p = .ok q ∧ pm.mem.access q n w = .ok (k, o)) ↔
    ((evalSem L ftz ctx (privSizes pm0)).access v n).isSome = true := by
  rw [← memShape_privSizes hsh]
  obtain ⟨hfirst, hbase, _, _⟩ := hsh; have hfirst' : firstId ≤ pm.base := hbase ▸ hfirst
  constructor
  · rintro ⟨as, p, q, k, o, haddr, hloc, hacc⟩
    obtain ⟨_, _, rfl, heq⟩ := address_ok haddr; cases heq
    obtain ⟨a, ha, hlive, hoff0, hoffn, _, _⟩ := access_ok hacc
    obtain ⟨hk, hpal, hpoff, _, hbang, _⟩ := priv_loc_ok hloc ha
    have hp0 : p.alloc ≠ 0 := by simp [firstId] at hfirst'; omega
    have hrange : pm.base ≤ p.alloc ∧ p.alloc < pm.base + pm.mem.allocs.size := by omega
    have hsub : p.alloc - pm.base = q.alloc - firstId := by omega
    simp only [TaintNIFull.Sem.access, evalSem, evalAddr, hp0, ite_false, privSizes,
      hrange, ite_true, hsub, hbang, hlive, hpoff, hoff0, hoffn, and_self, Option.isSome_some]
  · intro hacc
    cases v with
    | ptr as p =>
      simp only [TaintNIFull.Sem.access, evalSem, evalAddr] at hacc
      by_cases hp0 : p.alloc = 0; · simp [hp0] at hacc
      simp only [hp0, ite_false] at hacc
      by_cases hbounds : 0 ≤ p.off ∧ p.off + n ≤ privSizes pm p.alloc
      · obtain ⟨ho0, hon⟩ := hbounds; unfold privSizes at hon
        by_cases hrange : pm.base ≤ p.alloc ∧ p.alloc < pm.base + pm.mem.allocs.size
        · rw [ite_eq_left hrange] at hon
          have hidx : p.alloc - pm.base < pm.mem.allocs.size := by omega
          have hget : pm.mem.allocs[p.alloc - pm.base]! = pm.mem.allocs[p.alloc - pm.base]'hidx := by simp [hidx]
          dsimp only at hon; rw [hget] at hon
          cases hlive : (pm.mem.allocs[p.alloc - pm.base]'hidx).live with
          | false => rw [hlive] at hon; simp at hon; omega
          | true =>
            simp only [hlive, ite_true] at hon
            have hloc : pm.loc p = .ok ⟨p.alloc - pm.base + firstId, p.off⟩ := by
              simp [Concrete.Priv.loc, show ¬ (p.alloc < firstId) by omega, hrange, pure, Except.pure]
            have hgetm : pm.mem.get? (p.alloc - pm.base + firstId) = some (pm.mem.allocs[p.alloc - pm.base]'hidx) := by
              unfold Mem.get?; rw [ite_eq_right (by omega), Nat.add_sub_cancel, Array.getElem?_eq_getElem hidx]
            have hmacc : pm.mem.access ⟨p.alloc - pm.base + firstId, p.off⟩ n w = .ok (p.alloc - pm.base, p.off.toNat) := by
              rw [access_live pm.mem ⟨p.alloc - pm.base + firstId, p.off⟩ n w _ hgetm hlive]
              simp only [show 0 ≤ p.off ∧ p.off + n ≤ (pm.mem.allocs[p.alloc - pm.base]'hidx).size from ⟨ho0, hon⟩,
                and_self, ite_true, Nat.add_sub_cancel]
            exact ⟨as, p, _, p.alloc - pm.base, p.off.toNat, rfl, hloc, hmacc⟩
        · rw [ite_eq_right hrange] at hon; omega
      · simp [hbounds] at hacc
    | _ => simp [TaintNIFull.Sem.access, evalSem, evalAddr] at hacc

private theorem priv_access_eq_some {ctx : ThreadCtx} (hsh : MemShape pm0 pm)
    {v : Val} {as : Nat} {p q : Ptr} {n k o : Nat} {w : Bool}
    (haddr : Eval.address v = .ok (.ptr as p)) (hloc : pm.loc p = .ok q) (hacc : pm.mem.access q n w = .ok (k, o)) :
    (evalSem L ftz ctx (privSizes pm0)).access v n = some (p.alloc, p.off) := by
  have hs := (priv_access_iff (L := L) (ftz := ftz) (ctx := ctx) hsh v n w).1 ⟨as, p, q, k, o, haddr, hloc, hacc⟩
  obtain ⟨_, _, rfl, heq⟩ := address_ok haddr; cases heq
  unfold TaintNIFull.Sem.access at hs ⊢; simp only [evalSem, evalAddr] at hs ⊢
  by_cases hp0 : p.alloc = 0; · simp [hp0] at hs
  simp only [hp0, ite_false] at hs ⊢
  by_cases hb : 0 ≤ p.off ∧ p.off + n ≤ privSizes pm0 p.alloc <;> simp [hb] at hs ⊢

private theorem priv_access_eq_none {ctx : ThreadCtx} (hsh : MemShape pm0 pm) {v : Val} {n : Nat} {w : Bool}
    (hno : ¬ ∃ as p q k o, Eval.address v = .ok (.ptr as p) ∧ pm.loc p = .ok q ∧ pm.mem.access q n w = .ok (k, o)) :
    (evalSem L ftz ctx (privSizes pm0)).access v n = none := by
  cases ha : (evalSem L ftz ctx (privSizes pm0)).access v n with
  | none => rfl
  | some _ => exact absurd ((priv_access_iff (L := L) (ftz := ftz) (ctx := ctx) hsh v n w).2 (by simp [ha])) hno

private theorem rd_length {V B : Type} (s : TaintNIFull.St V B) (α : Nat) (o : Int) (n : Nat) :
    (s.rd α o n).length = n := by induction n generalizing o <;> simp [TaintNIFull.St.rd, *]

private theorem rd_getElem {V B : Type} (s : TaintNIFull.St V B) (α : Nat) (o : Int) :
    ∀ (n j : Nat) (hj : j < (s.rd α o n).length), (s.rd α o n)[j]'hj = s.mem α (o + j)
  | 0, _, hj => by simp [TaintNIFull.St.rd] at hj
  | _ + 1, 0, _ => by simp [TaintNIFull.St.rd]
  | n + 1, j + 1, hj => by
    simp only [TaintNIFull.St.rd, List.getElem_cons_succ]
    rw [rd_getElem s α (o + 1) n j (by simpa [TaintNIFull.St.rd] using hj)]; congr 1; omega

private theorem wr_get {V B : Type} (s : TaintNIFull.St V B) (α β : Nat) (p : Int) :
    ∀ (bs : List B) (o : Int),
      (s.wr α o bs).mem β p =
        if h : β = α ∧ o ≤ p ∧ p < o + bs.length then bs[(p - o).toNat]'(by omega) else s.mem β p
  | [], o => by simp [TaintNIFull.St.wr]; omega
  | _ :: bs, o => by
    simp only [TaintNIFull.St.wr, wr_get _ α β p bs (o + 1), List.length_cons, TaintNIFull.St.setMem]
    split
    · split; · simp [show (p - o).toNat = (p - (o + 1)).toNat + 1 by omega]
      omega
    · split
      · split; · simp [show (p - o).toNat = 0 by omega]
        omega
      · split; · omega
        rfl

private theorem switch_edgeMatch {bb : Nat} {dflt : Eval.Edge} {td : Nat}
    (hd : EdgeMatch P loc nregs consts bb dflt td) :
    ∀ (cases : List (UInt64 × Eval.Edge)) (ts : List Nat) (b : UInt64) (hlen : ts.length = cases.length),
      (∀ k (hk : k < cases.length), EdgeMatch P loc nregs consts bb (cases[k]'hk).2 (ts[k]'(hlen ▸ hk))) →
      ∃ t, (td :: ts)[(findValIdx b (cases.map Prod.fst)).elim 0 (· + 1)]? = some t ∧
        EdgeMatch P loc nregs consts bb ((cases.find? (·.1 == b)).elim dflt (·.2)) t
  | [], [], _, _, _ => ⟨td, rfl, hd⟩
  | (k0, e0) :: rest, t0 :: ts', b, hlen, hmatch => by
    simp only [List.map_cons, findValIdx, List.find?_cons]
    by_cases hkb : k0 == b
    · simp only [hkb, ite_true, Option.elim_some, List.getElem?_cons_succ, List.getElem?_cons_zero]
      exact ⟨t0, rfl, hmatch 0 (by simp)⟩
    · simp only [hkb, Bool.false_eq_true, ite_false]
      obtain ⟨t, ht, hem⟩ := switch_edgeMatch hd rest ts' b (by simpa using hlen)
        (fun j hj => hmatch (j + 1) (by simpa using hj))
      refine ⟨t, ?_, hem⟩; cases hf : findValIdx b (rest.map Prod.fst) <;> simp_all [Option.map]
  | [], _ :: _, _, hlen, _ | _ :: _, [], _, hlen, _ => by simp at hlen

private def StepSimRes (L : Layout) (ftz : Bool) (pm0 : Concrete.Priv)
    (fi nregs tmp : Nat) (loc : Nat → Nat × Nat) (consts : Nat → Option Val)
    (P : TaintNIFull.Prog EvalOp) (ctx : ThreadCtx) (c : TaintNIFull.Cf Val (UInt8 × UInt8))
    (out : Eval.Out Concrete.Priv α) : Prop :=
  match out with
  | .next t' pm' _ =>
    t'.ctx = ctx ∧ ∃ c', Step12 (evalSem L ftz ctx (privSizes pm0)) P (evalOrc L ftz ctx P) c c' ∧
      SimCfg pm0 fi nregs tmp loc consts t' pm' c'
  | .stop (.done _) _ _ _ => TaintNIFull.step (evalSem L ftz ctx (privSizes pm0)) P (evalOrc L ftz ctx P) c = .done
  | .stop (.fault _ _) _ _ _ => Fault12 (evalSem L ftz ctx (privSizes pm0)) P (evalOrc L ftz ctx P) c
  | .stop _ _ _ _ => False

private theorem sim_op_step {t : Eval.Thread} {c : TaintNIFull.Cf Val (UInt8 × UInt8)}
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
      TaintNIFull.step (evalSem L ftz t.ctx (privSizes pm0)) P (evalOrc L ftz t.ctx P) c = .fault c.b c.i (.prim flt) := by
  cases hdet : evalOpDet L ftz t.ctx k (args.map c.s.reg) with
  | error flt => simp [TaintNIFull.step, evalSem, hB, hI, hdet]
  | ok v =>
    refine ⟨⟨c.b, c.i + 1, c.s.setReg d v⟩, ?_, fun _ =>
      ⟨hcfg.fn_eq, hcfg.stack_nil, hcfg.allocs_nil, hnext, simState_setReg hcfg.state hd v⟩⟩
    have horc : evalOrc L ftz t.ctx P c.b c.i (args.map c.s.reg) = v := by
      unfold evalOrc; simp only [hB, bind, Option.bind, hI, hdet, Except.toOption, Option.getD_some]
    simp only [TaintNIFull.step, evalSem, hB, hI, hdet]
    cases isUndet k (args.map c.s.reg) <;> simp [horc]

private theorem sim_jump_step {t : Eval.Thread} {c : TaintNIFull.Cf Val (UInt8 × UInt8)}
    {e : Eval.Edge} {tgt : Nat} (hcfg : SimCfg pm0 fi f.nregs tmp loc consts t pm c)
    (he : EdgeMatch P loc f.nregs consts c.b e tgt) :
    ∃ c', TaintNIFull.jump (F := Fault) P c tgt = .next c' ∧
      SimCfg pm0 fi f.nregs tmp loc consts
        { t with pc := e.pc, regs := Eval.applyMoves t.regs e.moves, steps := t.steps + 1 } pm c' := by
  obtain ⟨hloc, X, ms, hX, hms, hmm⟩ := he
  exact ⟨⟨tgt, 0, c.s.setRegs (ms.map fun m => (m.1, c.s.reg m.2))⟩, by simp [TaintNIFull.jump, hX, hms],
    ⟨hcfg.fn_eq, hcfg.stack_nil, hcfg.allocs_nil, hloc, simState_applyMoves hcfg.state hmm⟩⟩

private theorem sim_op_ok {ctx : ThreadCtx} {pc rdst depth steps pend : Nat} {notes notes' : UInt8}
    {c : TaintNIFull.Cf Val (UInt8 × UInt8)} {bk : TaintNIFull.Blk EvalOp}
    {d : Nat} {k : EvalOp} {args : List Nat} {acc' : α} {v : Val}
    (hcfg : SimCfg pm0 fi f.nregs tmp loc consts ⟨ctx, fi, pc, regs, [], rdst, [], depth, steps, notes, pend⟩ pm c)
    (hB : P[c.b]? = some bk) (hI : bk.body[c.i]? = some (.op d k args))
    (hd : d < f.nregs) (hnext : loc (pc + 1) = (c.b, c.i + 1)) :
    evalOpDet L ftz ctx k (args.map c.s.reg) = .ok v →
    StepSimRes L ftz pm0 fi f.nregs tmp loc consts P ctx c
      (Eval.Out.next ⟨ctx, fi, pc + 1, regs.setIfInBounds d v, [], rdst, [], depth, steps + 1, notes', pend⟩ pm acc') := by
  intro heq; have hsim := sim_op_step (L := L) (ftz := ftz) hcfg hB hI hd hnext
  rw [heq] at hsim; obtain ⟨c', hst, hcf⟩ := hsim; exact ⟨rfl, c', .inl hst, hcf notes'⟩

private theorem sim_op_err {ctx : ThreadCtx} {pc rdst depth steps pend : Nat} {notes : UInt8}
    {t' : Eval.Thread} {c : TaintNIFull.Cf Val (UInt8 × UInt8)}
    {bk : TaintNIFull.Blk EvalOp} {d line : Nat} {k : EvalOp} {args : List Nat} {acc : α} {flt : Fault}
    (hcfg : SimCfg pm0 fi f.nregs tmp loc consts ⟨ctx, fi, pc, regs, [], rdst, [], depth, steps, notes, pend⟩ pm c)
    (hB : P[c.b]? = some bk) (hI : bk.body[c.i]? = some (.op d k args))
    (hd : d < f.nregs) (hnext : loc (pc + 1) = (c.b, c.i + 1)) :
    evalOpDet L ftz ctx k (args.map c.s.reg) = .error flt →
    StepSimRes L ftz pm0 fi f.nregs tmp loc consts P ctx c (Eval.Out.stop (.fault flt line) t' pm acc) := by
  intro heq; have hsim := sim_op_step (L := L) (ftz := ftz) hcfg hB hI hd hnext
  rw [heq] at hsim; exact .inl ⟨_, _, _, hsim⟩

private theorem sim_put_r {ctx : ThreadCtx} {pc rdst depth steps pend : Nat} {notes : UInt8}
    {c : TaintNIFull.Cf Val (UInt8 × UInt8)} {bk : TaintNIFull.Blk EvalOp}
    {d line : Nat} {insNote n : UInt8} {k : EvalOp} {args : List Nat}
    {hook : Eval.Hook α} {acc : α} {r : R Val}
    (hcfg : SimCfg pm0 fi f.nregs tmp loc consts ⟨ctx, fi, pc, regs, [], rdst, [], depth, steps, notes, pend⟩ pm c)
    (hB : P[c.b]? = some bk) (hI : bk.body[c.i]? = some (.op d k args))
    (hd : d < f.nregs) (hnext : loc (pc + 1) = (c.b, c.i + 1)) :
    evalOpDet L ftz ctx k (args.map c.s.reg) = r →
    StepSimRes L ftz pm0 fi f.nregs tmp loc consts P ctx c
      (match r with
        | .ok v => let n' := n ||| insNote
          Eval.Out.next ⟨ctx, fi, pc + 1, regs.setIfInBounds d v, [], rdst, [], depth,
            steps + 1, notes ||| n', pend⟩ pm (hook acc line v n')
        | .error flt => Eval.Out.stop (.fault flt line)
            ⟨ctx, fi, pc, regs, [], rdst, [], depth, steps + 1, notes, pend⟩ pm acc) := by
  intro heq; have hsim := sim_op_step (L := L) (ftz := ftz) hcfg hB hI hd hnext
  rw [heq] at hsim
  cases r with
  | error _ => exact .inl ⟨_, _, _, hsim⟩
  | ok _ => obtain ⟨c', hst, hcf⟩ := hsim; exact ⟨rfl, c', .inl hst, hcf _⟩

private theorem sim_gput_r {ctx : ThreadCtx} {pc rdst depth steps pend : Nat} {notes : UInt8}
    {c : TaintNIFull.Cf Val (UInt8 × UInt8)} {bk : TaintNIFull.Blk EvalOp}
    {d line : Nat} {insNote n : UInt8} {k : EvalOp} {args : List Nat}
    {hook : Eval.Hook α} {acc : α} {cond : Bool} {flt0 : Fault} {r : R Val}
    (hcfg : SimCfg pm0 fi f.nregs tmp loc consts ⟨ctx, fi, pc, regs, [], rdst, [], depth, steps, notes, pend⟩ pm c)
    (hB : P[c.b]? = some bk) (hI : bk.body[c.i]? = some (.op d k args))
    (hd : d < f.nregs) (hnext : loc (pc + 1) = (c.b, c.i + 1)) :
    (evalOpDet L ftz ctx k (args.map c.s.reg) = if cond then .error flt0 else r) →
    StepSimRes L ftz pm0 fi f.nregs tmp loc consts P ctx c
      (if cond then Eval.Out.stop (.fault flt0 line)
          ⟨ctx, fi, pc, regs, [], rdst, [], depth, steps + 1, notes, pend⟩ pm acc
       else match r with
        | .ok v => let n' := n ||| insNote
          Eval.Out.next ⟨ctx, fi, pc + 1, regs.setIfInBounds d v, [], rdst, [], depth,
            steps + 1, notes ||| n', pend⟩ pm (hook acc line v n')
        | .error flt => Eval.Out.stop (.fault flt line)
            ⟨ctx, fi, pc, regs, [], rdst, [], depth, steps + 1, notes, pend⟩ pm acc) := by
  intro heq; have hsim := sim_op_step (L := L) (ftz := ftz) hcfg hB hI hd hnext
  cases cond with
  | true => rw [ite_eq_left rfl] at heq ⊢; rw [heq] at hsim; exact .inl ⟨_, _, _, hsim⟩
  | false =>
    rw [ite_eq_right Bool.false_ne_true] at heq ⊢; rw [heq] at hsim
    cases r with
    | error _ => exact .inl ⟨_, _, _, hsim⟩
    | ok _ => obtain ⟨c', hst, hcf⟩ := hsim; exact ⟨rfl, c', .inl hst, hcf _⟩

private theorem sim_load_step {p : Eval.Prog} {hook : Eval.Hook α}
    {ctx : ThreadCtx} {pc rdst depth steps pend : Nat} {notes : UInt8} {acc : α}
    {c : TaintNIFull.Cf Val (UInt8 × UInt8)} {bk : TaintNIFull.Blk EvalOp}
    {ty : Ty} {a : Eval.Opnd} {al : Option Nat} {d line : Nat} {insNote : UInt8} {ra : Nat} {info : Info}
    (hcfg : SimCfg pm0 fi f.nregs tmp loc consts ⟨ctx, fi, pc, regs, [], rdst, [], depth, steps, notes, pend⟩ pm c)
    (hsh_false : ∀ v, p.shared v = false)
    (hB : P[c.b]? = some bk) (hd : d < f.nregs) (hnext : loc (pc + 1) = (c.b, c.i + 2))
    (hra : OpndReg f.nregs consts a ra) (hinfo : L.info ty = .ok info)
    (hfit : FitsRead L layoutFuel ty info.size)
    (hI1 : bk.body[c.i]? = some (.load tmp ra info.size))
    (hI2 : bk.body[c.i + 1]? = some (.op d (.decode ty info.size) [tmp])) :
    StepSimRes L ftz pm0 fi f.nregs tmp loc consts P ctx c
      (match Eval.address (Eval.fetch regs a) with
        | .ok ptr =>
          if p.shared ptr then Eval.Out.stop (.load ty ptr al line)
            ⟨ctx, fi, pc + 1, regs, [], rdst, [], depth, steps + 1, notes, d⟩ pm acc
          else match (Concrete.ops L ftz).load pm ty ptr al with
            | .ok v => let n' := (0 : UInt8) ||| insNote
              Eval.Out.next ⟨ctx, fi, pc + 1, regs.setIfInBounds d v, [], rdst, [], depth,
                steps + 1, notes ||| n', pend⟩ pm (hook acc line v n')
            | .error flt => Eval.Out.stop (.fault flt line)
                ⟨ctx, fi, pc, regs, [], rdst, [], depth, steps + 1, notes, pend⟩ pm acc
        | .error flt => Eval.Out.stop (.fault flt line)
            ⟨ctx, fi, pc, regs, [], rdst, [], depth, steps + 1, notes, pend⟩ pm acc) := by
  have hfa := simState_opnd hcfg.state hra
  have hfail (hno : ¬ ∃ as p q k o, Eval.address (Eval.fetch regs a) = .ok (.ptr as p) ∧ pm.loc p = .ok q ∧ pm.mem.access q info.size false = .ok (k, o)) :
      Fault12 (evalSem L ftz ctx (privSizes pm0)) P (evalOrc L ftz ctx P) c :=
    .inl ⟨c.b, c.i, .mem (c.s.reg ra) info.size false, by
      simp [TaintNIFull.step, hB, hI1, hfa, priv_access_eq_none hcfg.state.shape hno]⟩
  cases haddr : Eval.address (Eval.fetch regs a) with
  | error _ => exact hfail fun ⟨_, _, _, _, _, ha', _⟩ => by rw [haddr] at ha'; cases ha'
  | ok ptr =>
    obtain ⟨as, ptr', _, rfl⟩ := address_ok haddr
    simp only [hsh_false, Bool.false_eq_true, ite_false, Concrete.ops]
    cases hloc : pm.loc ptr' with
    | error _ =>
      simp only [bind, Except.bind]
      exact hfail fun ⟨_, _, _, _, _, ha', hl', _⟩ => by rw [haddr] at ha'; cases ha'; rw [hloc] at hl'; cases hl'
    | ok q =>
      simp only [bind, Except.bind, Mem.load, hinfo]
      cases hmacc : pm.mem.access q info.size false with
      | error _ =>
        simp only [Except.mapError]
        exact hfail fun ⟨_, _, _, _, _, ha', hl', hm'⟩ => by
          rw [haddr] at ha'; cases ha'; rw [hloc] at hl'; cases hl'; rw [hmacc] at hm'; cases hm'
      | ok ko =>
        obtain ⟨k, o⟩ := ko
        have hsome : (evalSem L ftz ctx (privSizes pm0)).access (c.s.reg ra) info.size = some (ptr'.alloc, ptr'.off) :=
          hfa ▸ priv_access_eq_some hcfg.state.shape haddr hloc hmacc
        obtain ⟨alloc, hgeta, _, hoff0, hoffn, hk_eq, ho_eq⟩ := access_ok hmacc
        obtain ⟨hklt, hpal, hpoff, _, hbang, hgetk⟩ := priv_loc_ok hloc hgeta
        let bs := c.s.rd ptr'.alloc ptr'.off info.size
        let c1 : TaintNIFull.Cf Val (UInt8 × UInt8) := ⟨c.b, c.i + 1, c.s.setReg tmp (decBytes L info.size bs)⟩
        have hstep1 : TaintNIFull.step (evalSem L ftz ctx (privSizes pm0)) P (evalOrc L ftz ctx P) c = .next c1 := by
          unfold TaintNIFull.step; rw [hB]; dsimp only; rw [hI1]; dsimp only; rw [hsome]; rfl
        obtain ⟨d', s', hunp, hbytes⟩ := unpackBytes_decBytes L info.size bs (rd_length _ _ _ _)
        have hdec_eq : L.decode ty d' s' 0 = L.decode ty alloc.data alloc.state o := by
          refine decode_congr L ty d' s' alloc.data alloc.state 0 o info.size (fun j hj => ?_) hfit
          simp only [Nat.zero_add]; have hb := hbytes j hj
          have h1 := rd_getElem c.s ptr'.alloc ptr'.off info.size j (by rw [rd_length]; exact hj)
          have h3 : o + j < alloc.size := by simp [Alloc.size] at hoffn ⊢; omega
          have h4 : (c.s.rd ptr'.alloc ptr'.off info.size)[j]'(by rw [rd_length]; exact hj) =
              (alloc.data.get! (o + j), alloc.state.get! (o + j)) := by
            rw [h1, hpal, show ptr'.off + (j : Int) = ((o + j : Nat) : Int) by omega]
            exact (hcfg.state.mem_eq (q.alloc - firstId) hklt (o + j) (hgetk.symm ▸ h3)).trans (by rw [hgetk])
          exact ⟨hb.1.trans (congrArg Prod.fst h4), hb.2.trans (congrArg Prod.snd h4)⟩
        have hdet2 : evalOpDet L ftz ctx (.decode ty info.size) [c1.s.reg tmp] = L.decode ty alloc.data alloc.state o := by
          simp [c1, TaintNIFull.St.setReg, evalOpDet, hunp, hdec_eq]
        dsimp only; rw [hk_eq, hbang]
        cases hdec : L.decode ty alloc.data alloc.state o with
        | error flt =>
          rw [hdec] at hdet2; simp only [Except.mapError]
          exact .inr ⟨c1, c.b, c.i + 1, .prim flt, hstep1, by simp [TaintNIFull.step, evalSem, hB, hI2, hdet2, c1]⟩
        | ok v =>
          rw [hdec] at hdet2; dsimp only [pure, Except.pure, Except.mapError]
          exact ⟨rfl, ⟨c.b, c.i + 2, c1.s.setReg d v⟩,
            .inr ⟨c1, hstep1, by simp [TaintNIFull.step, evalSem, hB, hI2, hdet2, isUndet, c1]⟩,
            ⟨rfl, rfl, rfl, hnext, simState_setReg (simState_setTmp hcfg.state _) hd v⟩⟩

private theorem sim_store_step {p : Eval.Prog} {hook : Eval.Hook α}
    {ctx : ThreadCtx} {pc rdst depth steps pend : Nat} {notes : UInt8} {acc : α}
    {c : TaintNIFull.Cf Val (UInt8 × UInt8)} {bk : TaintNIFull.Blk EvalOp}
    {ins : Eval.PI} {ty : Ty} {v a : Eval.Opnd} {al : Option Nat} {rv ra : Nat} {info : Info}
    (hcfg : SimCfg pm0 fi f.nregs tmp loc consts ⟨ctx, fi, pc, regs, [], rdst, [], depth, steps, notes, pend⟩ pm c)
    (hsh_false : ∀ v, p.shared v = false) (hfn_get : p.fns.getD fi default = f)
    (hins_eq : f.code.getD pc default = ins) (hop : ins.op = .store ty v a al)
    (hB : P[c.b]? = some bk) (hnext : loc (pc + 1) = (c.b, c.i + 2))
    (hrv : OpndReg f.nregs consts v rv) (hra : OpndReg f.nregs consts a ra) (hinfo : L.info ty = .ok info)
    (hI1 : bk.body[c.i]? = some (.op tmp (.encode ty info.size) [rv]))
    (hI2 : bk.body[c.i + 1]? = some (.store ra tmp info.size)) :
    StepSimRes L ftz pm0 fi f.nregs tmp loc consts P ctx c
      (Eval.step (Concrete.ops L ftz) p hook ⟨ctx, fi, pc, regs, [], rdst, [], depth, steps, notes, pend⟩ pm acc) := by
  unfold Eval.step; simp only [hfn_get, hins_eq, hop]
  have hfv := simState_opnd hcfg.state hrv
  by_cases hunset : Eval.isUnset (Eval.fetch regs v) = true
  · rw [ite_eq_left hunset]
    exact .inl ⟨c.b, c.i, .prim (.unsupported "use of a local before its definition"),
      by simp [TaintNIFull.step, evalSem, hB, hI1, hfv, evalOpDet, guardUnset, errUnset, hunset]⟩
  · rw [ite_eq_right hunset]
    cases henc : L.encode ty (Eval.fetch regs v) info.size with
    | error eflt =>
      have hstep1 : TaintNIFull.step (evalSem L ftz ctx (privSizes pm0)) P (evalOrc L ftz ctx P) c = .fault c.b c.i (.prim eflt) := by
        simp [TaintNIFull.step, evalSem, hB, hI1, hfv, evalOpDet, guardUnset, hunset, henc]
      cases haddr : Eval.address (Eval.fetch regs a) with
      | error _ => exact .inl ⟨_, _, _, hstep1⟩
      | ok ptr =>
        obtain ⟨_, ptr', _, rfl⟩ := address_ok haddr
        simp only [hsh_false, Bool.false_eq_true, ite_false, Concrete.ops, bind, Except.bind]
        cases pm.loc ptr' with
        | error _ => exact .inl ⟨_, _, _, hstep1⟩
        | ok q =>
          simp only [Mem.store, hinfo, bind, Except.bind]
          cases pm.mem.access q info.size true <;> simp only [henc, Except.mapError] <;> exact .inl ⟨_, _, _, hstep1⟩
    | ok dcs =>
      obtain ⟨dc, sc⟩ := dcs
      let bs := (List.range info.size).map fun j => (dc.get! j, sc.get! j)
      let packed := decBytes L info.size bs
      let c1 : TaintNIFull.Cf Val (UInt8 × UInt8) := ⟨c.b, c.i + 1, c.s.setReg tmp packed⟩
      have hstep1 : TaintNIFull.step (evalSem L ftz ctx (privSizes pm0)) P (evalOrc L ftz ctx P) c = .next c1 := by
        simp [TaintNIFull.step, evalSem, hB, hI1, hfv, evalOpDet, guardUnset, hunset, henc, isUndet,
          pure, Except.pure, c1, packed, bs]
      have hs1 := simState_setTmp hcfg.state packed
      have hfa1 : c1.s.reg ra = Eval.fetch regs a := simState_opnd hs1 hra
      have hfail2 (hno : ¬ ∃ as p q k o, Eval.address (Eval.fetch regs a) = .ok (.ptr as p) ∧ pm.loc p = .ok q ∧ pm.mem.access q info.size true = .ok (k, o)) :
          Fault12 (evalSem L ftz ctx (privSizes pm0)) P (evalOrc L ftz ctx P) c :=
        .inr ⟨c1, c.b, c.i + 1, .mem (c1.s.reg ra) info.size true, hstep1, by
          simp [TaintNIFull.step, hB, hI2, show (c.s.setReg tmp packed).reg ra = Eval.fetch regs a from hfa1,
            priv_access_eq_none hcfg.state.shape hno, c1]⟩
      cases haddr : Eval.address (Eval.fetch regs a) with
      | error _ => exact hfail2 fun ⟨_, _, _, _, _, ha', _⟩ => by rw [haddr] at ha'; cases ha'
      | ok ptr =>
        obtain ⟨as, ptr', _, rfl⟩ := address_ok haddr
        simp only [hsh_false, Bool.false_eq_true, ite_false, Concrete.ops, bind, Except.bind]
        cases hloc : pm.loc ptr' with
        | error _ => exact hfail2 fun ⟨_, _, _, _, _, ha', hl', _⟩ => by rw [haddr] at ha'; cases ha'; rw [hloc] at hl'; cases hl'
        | ok q =>
          cases hmstore : Mem.store L pm.mem ty (Eval.fetch regs v) q with
          | error _ =>
            simp only [hmstore, Except.mapError]
            exact hfail2 fun ⟨_, _, _, _, _, ha', hl', hm'⟩ => by
              rw [haddr] at ha'; cases ha'; rw [hloc] at hl'; cases hl'
              simp [Mem.store, hinfo, hm', henc, bind, Except.bind, pure, Except.pure] at hmstore
          | ok m' =>
            simp only [hmstore, Except.mapError, pure, Except.pure]
            obtain ⟨_, _, _, alloc, hi', henc', hgeta, hlive, hoff0, hoffn, hm'⟩ := store_ok hmstore
            rw [hinfo] at hi'; cases hi'; rw [henc] at henc'; cases henc'
            obtain ⟨hklt, hpal, hpoff, hgetk?, _, _⟩ := priv_loc_ok hloc hgeta
            have hmacc_ok : pm.mem.access q info.size true = .ok (q.alloc - firstId, q.off.toNat) := by
              rw [access_live pm.mem q info.size true alloc hgeta hlive]
              simp only [show 0 ≤ q.off ∧ q.off + info.size ≤ alloc.size from ⟨hoff0, hoffn⟩, and_self, ite_true]
            have hsome : (evalSem L ftz ctx (privSizes pm0)).access (c1.s.reg ra) info.size = some (ptr'.alloc, ptr'.off) :=
              hfa1 ▸ priv_access_eq_some hcfg.state.shape haddr hloc hmacc_ok
            have hrt : encBytes L info.size (c1.s.reg tmp) = bs := by
              simp only [c1, TaintNIFull.St.setReg, ite_true, packed, bs]; exact encBytes_decBytes_inv L info.size dc sc
            let c2 : TaintNIFull.Cf Val (UInt8 × UInt8) := ⟨c.b, c.i + 2, c1.s.wr ptr'.alloc ptr'.off bs⟩
            have hstep2 : TaintNIFull.step (evalSem L ftz ctx (privSizes pm0)) P (evalOrc L ftz ctx P) c1 = .next c2 := by
              unfold TaintNIFull.step; rw [hB]; dsimp only; rw [hI2]; dsimp only; rw [hsome]; simp [evalSem, hrt, c1, c2]
            have hm'_size : m'.allocs.size = pm.mem.allocs.size := by
              unfold Mem.store at hmstore
              simp only [hinfo, hmacc_ok, henc, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hmstore
              subst hmstore; simp
            have hm'_get : ∀ j, m'.allocs[j]? =
                if j = q.alloc - firstId then some (alloc.put q.off.toNat dc sc info.size) else pm.mem.allocs[j]? := fun j => by
              have h := hm' (firstId + j)
              simp only [Mem.get?, show ¬ (firstId + j < firstId) by omega, ite_false, Nat.add_sub_cancel_left] at h
              have hfq := (get?_some hgeta).1
              by_cases hj : j = q.alloc - firstId
              · rw [ite_eq_left hj]; rwa [ite_eq_left (by omega)] at h
              · rw [ite_eq_right hj]; rwa [ite_eq_right (by omega)] at h
            have hshape' : MemShape pm0 { pm with mem := m' } := by
              obtain ⟨hfirst, hbase, hsz, hall⟩ := hcfg.state.shape
              refine ⟨hfirst, hbase, by simp [hm'_size, hsz], fun j => ?_⟩
              rw [← hall j, hm'_get j]; split
              · next hj => rw [hj, hgetk?]; simp [Alloc.put, Alloc.size, size_copyIn]
              · rfl
            have hmem' : ∀ k (hk : k < m'.allocs.size) (o : Nat), o < m'.allocs[k].size →
                (c1.s.wr ptr'.alloc ptr'.off bs).mem (pm.base + k) o =
                  (m'.allocs[k].data.get! o, m'.allocs[k].state.get! o) := fun k hk o ho => by
              have hk' : k < pm.mem.allocs.size := hm'_size ▸ hk
              rw [wr_get]; have hmk := hm'_get k; have hblen : bs.length = info.size := by simp [bs]
              by_cases hkq : k = q.alloc - firstId
              · have hmk' : m'.allocs[k] = alloc.put q.off.toNat dc sc info.size := by
                  rw [ite_eq_left hkq, Array.getElem?_eq_getElem hk] at hmk; exact Option.some.inj hmk
                rw [hmk'] at ho ⊢; simp only [Alloc.put, Alloc.size, size_copyIn, get!_copyIn] at ho ⊢
                have hst : o < alloc.state.size := alloc.wf ▸ ho
                by_cases hwin : ptr'.off ≤ (o : Int) ∧ (o : Int) < ptr'.off + bs.length
                · simp only [show pm.base + k = ptr'.alloc ∧ ptr'.off ≤ (o : Int) ∧ (o : Int) < ptr'.off + bs.length by omega,
                    dite_true, and_self, Nat.add_zero,
                    ite_eq_left (show q.off.toNat ≤ o ∧ o < q.off.toNat + info.size ∧ o < alloc.data.size by omega),
                    ite_eq_left (show q.off.toNat ≤ o ∧ o < q.off.toNat + info.size ∧ o < alloc.state.size by omega),
                    show ((o : Int) - ptr'.off).toNat = o - q.off.toNat by omega, bs, List.getElem_map, List.getElem_range]
                · simp only [show ¬ (pm.base + k = ptr'.alloc ∧ ptr'.off ≤ (o : Int) ∧ (o : Int) < ptr'.off + bs.length) by omega,
                    dite_false,
                    ite_eq_right (show ¬ (q.off.toNat + 0 ≤ o ∧ o < q.off.toNat + 0 + info.size ∧ o < alloc.data.size) by omega),
                    ite_eq_right (show ¬ (q.off.toNat + 0 ≤ o ∧ o < q.off.toNat + 0 + info.size ∧ o < alloc.state.size) by omega)]
                  have hgetk' : pm.mem.allocs[k] = alloc := by
                    have hq := hgetk?; rw [← hkq, Array.getElem?_eq_getElem hk'] at hq; exact Option.some.inj hq
                  simpa [hgetk'] using hs1.mem_eq k hk' o (hgetk'.symm ▸ ho)
              · have hmk' : m'.allocs[k] = pm.mem.allocs[k] := by
                  rw [ite_eq_right hkq, Array.getElem?_eq_getElem hk, Array.getElem?_eq_getElem hk'] at hmk; exact Option.some.inj hmk
                rw [hmk'] at ho ⊢
                simp only [show ¬ (pm.base + k = ptr'.alloc ∧ ptr'.off ≤ (o : Int) ∧ (o : Int) < ptr'.off + bs.length) by omega, dite_false]
                exact hs1.mem_eq k hk' o ho
            exact ⟨rfl, c2, .inr ⟨c1, hstep1, hstep2⟩, ⟨rfl, rfl, rfl, hnext,
              ⟨hs1.regs_size, hs1.tmp_ge, hs1.consts_disj,
                fun r hr => by rw [TaintNIFull.wr_reg]; exact hs1.reg_eq r hr,
                fun r cv hcv => by rw [TaintNIFull.wr_reg]; exact hs1.const_eq r cv hcv, hshape', hmem'⟩⟩⟩

private theorem sim_ibin_step {p : Eval.Prog} {hook : Eval.Hook α}
    {ctx : ThreadCtx} {pc rdst depth steps pend : Nat} {notes : UInt8} {acc : α}
    {c : TaintNIFull.Cf Val (UInt8 × UInt8)} {bk : TaintNIFull.Blk EvalOp}
    {ins : Eval.PI} {op : BinOp} {fl : Flags} {lane : Ty} {x y : Eval.Opnd} {rs : List Nat}
    (hcfg : SimCfg pm0 fi f.nregs tmp loc consts ⟨ctx, fi, pc, regs, [], rdst, [], depth, steps, notes, pend⟩ pm c)
    (hfn_get : p.fns.getD fi default = f) (hins_eq : f.code.getD pc default = ins)
    (hop : ins.op = .ibin op fl lane x y) (hdiv : DivTyped (.ibin op fl lane x y) regs)
    (hB : P[c.b]? = some bk) (hd : ins.dst < f.nregs) (hnext : loc (pc + 1) = (c.b, c.i + 1))
    (hrel : IR.EvalDomain.ListRel (OpndReg f.nregs consts) [x, y] rs)
    (hI : bk.body[c.i]? = some (.op ins.dst (.ibin op fl lane (ins.note &&& noteApprox != 0)) rs)) :
    StepSimRes L ftz pm0 fi f.nregs tmp loc consts P ctx c
      (Eval.step (Concrete.ops L ftz) p hook ⟨ctx, fi, pc, regs, [], rdst, [], depth, steps, notes, pend⟩ pm acc) := by
  have hmap := simState_opnds hcfg.state hrel
  have hdet : evalOpDet L ftz ctx (.ibin op fl lane (ins.note &&& noteApprox != 0)) (rs.map c.s.reg) =
      match Eval.fetch regs x, Eval.fetch regs y with
      | .int .., .int .. => Concrete.ibin op fl (Eval.fetch regs x) (Eval.fetch regs y)
      | _, _ =>
        if Eval.isUnset (Eval.fetch regs x) || Eval.isUnset (Eval.fetch regs y) then errUnset
        else Eval.lift2 (Eval.ibinLane (Concrete.ops L ftz) op fl lane) (Eval.fetch regs x) (Eval.fetch regs y) := by
    simp only [hmap, List.map_cons, List.map_nil, evalOpDet, guardUnset]
    by_cases hdz : (Eval.isDiv op && isZeroInt (Eval.fetch regs y)) = true
    · rw [ite_eq_left hdz]; obtain ⟨hdivop, hzy⟩ := Bool.and_eq_true (Eval.isDiv op) _ ▸ hdz
      cases hy : Eval.fetch regs y with
      | int w b =>
        rw [hy] at hzy; obtain ⟨hokw, rfl⟩ := by simpa [isZeroInt, Bool.and_eq_true, beq_iff_eq] using hzy
        rcases hdiv hdivop w hy hokw with ⟨xv, hx⟩ | hx
        · rw [hx]; simp only [Concrete.ibin, beq_self_eq_true, hokw, Bool.and_true, ite_true]
          cases op <;> simp [Eval.isDiv] at hdivop <;> simp [Int.V.binS, Int.udiv, Int.urem, Int.sdiv, Int.srem]
        · rw [hx]; have hw64 : w ≤ 64 := (by simp [Concrete.okW] at hokw; exact hokw.2)
          simp only [Eval.isUnset, Bool.or_false, Bool.false_eq_true, ite_false, Eval.lift2, Eval.ibinLane,
            Eval.choose, Eval.zeroLeaf, hw64, Option.getD_some, Concrete.ops, Concrete.ibin, beq_self_eq_true, hokw, Bool.and_true, ite_true]
          cases op <;> simp [Eval.isDiv] at hdivop <;> simp [Int.V.binS, Int.udiv, Int.urem, Int.sdiv, Int.srem]
      | _ => rw [hy] at hzy; simp [isZeroInt] at hzy
    · rw [ite_eq_right hdz]; cases hx : Eval.fetch regs x <;> cases hy : Eval.fetch regs y <;> simp [Eval.isUnset]
  unfold Eval.step; simp only [hfn_get, hins_eq, hop]
  split
  · next w1 b1 w2 b2 h1 h2 =>
    rw [h1, h2] at hdet ⊢; dsimp only at hdet
    exact sim_put_r hcfg hB hI hd hnext hdet
  · next v1 v2 hnot =>
    have hdet' : evalOpDet L ftz ctx (.ibin op fl lane (ins.note &&& noteApprox != 0)) (rs.map c.s.reg) =
        if Eval.isUnset (Eval.fetch regs x) || Eval.isUnset (Eval.fetch regs y) then
          .error (.unsupported "use of a local before its definition")
        else Eval.lift2 (Eval.ibinLane (Concrete.ops L ftz) op fl lane) (Eval.fetch regs x) (Eval.fetch regs y) := by
      rw [hdet]; split
      · next w1 b1 w2 b2 h1 h2 => exact (hnot w1 b1 w2 b2 (by rw [h1]) (by rw [h2])).elim
      · rfl
    exact sim_gput_r hcfg hB hI hd hnext hdet'

end SimHelpers

/-- **Single-step concrete evaluator simulation.** -/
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
  have hfn_get : p.fns.getD t.fn default = f := by rw [hcfg.fn_eq, Array.getD_eq_getD_getElem?, hps.fn_eq]; rfl
  have his := hps.instrs t.pc; unfold InstrSim at his; rw [hcfg.loc_eq] at his
  obtain ⟨bk, hB, his⟩ := his
  have hsh_false : ∀ v, p.shared v = false := fun v => by cases v <;> simp [Eval.Prog.shared, hps.yieldShared_false]
  obtain ⟨ctx, tfn, pc, regs, allocs, rdst, stack, depth, steps, notes, pend⟩ := t
  have hfn_eq : tfn = fi := hcfg.fn_eq; have hstack : stack = [] := hcfg.stack_nil; have hallocs : allocs = [] := hcfg.allocs_nil
  subst hfn_eq hstack hallocs
  simp only [StepOK, hfn_get] at hok; obtain ⟨hdiv, hret⟩ := hok
  generalize hins_eq : f.code.getD pc default = ins at his hdiv hret
  rcases ins with ⟨iop, idst, iline, inote⟩
  dsimp only at his
  change StepSimRes L ftz pm0 tfn f.nregs tmp loc consts P ctx c _
  unfold Eval.step; simp only [hfn_get, hins_eq]
  cases iop with
  | ibin op fl lane x y =>
    obtain ⟨hd, hnext, rs, hrel, hI⟩ := his
    have h := sim_ibin_step (L := L) (ftz := ftz) (hook := hook) (acc := acc) hcfg hfn_get hins_eq rfl hdiv hB hd hnext hrel hI
    unfold Eval.step at h; simp only [hfn_get, hins_eq] at h; exact h
  | fbin op fl fk x y =>
    obtain ⟨hd, hnext, rs, hrel, hI⟩ := his; have hm := simState_opnds hcfg.state hrel; dsimp only
    split
    · next k1 b1 k2 b2 h1 h2 =>
      rw [h1, h2]
      exact sim_put_r hcfg hB hI hd hnext (by simp only [hm, List.map_cons, List.map_nil, evalOpDet, guardUnset, h1, h2, Eval.isUnset, Bool.or_self, Bool.false_eq_true, ↓reduceIte]; rfl)
    · exact sim_gput_r hcfg hB hI hd hnext (by simp only [hm, List.map_cons, List.map_nil, evalOpDet, guardUnset, errUnset])
  | icmp pr lane x y =>
    obtain ⟨hd, hnext, rs, hrel, hI⟩ := his; have hm := simState_opnds hcfg.state hrel; dsimp only
    split
    · next w1 b1 w2 b2 h1 h2 =>
      rw [h1, h2]
      exact sim_put_r hcfg hB hI hd hnext (by simp only [hm, List.map_cons, List.map_nil, evalOpDet, guardUnset, h1, h2, Eval.isUnset, Bool.or_self, Bool.false_eq_true, ↓reduceIte]; rfl)
    · exact sim_gput_r hcfg hB hI hd hnext (by simp only [hm, List.map_cons, List.map_nil, evalOpDet, guardUnset, errUnset])
  | fcmp _ _ _ _ _ | fneg _ _ _ | freeze _ | select _ _ _ _ | cast _ _ _ _ _ _ | insertvalue _ _ _ =>
    obtain ⟨hd, hnext, rs, hrel, hI⟩ := his; dsimp only
    exact sim_gput_r hcfg hB hI hd hnext (by simp only [simState_opnds hcfg.state hrel, List.map_cons, List.map_nil, evalOpDet, guardUnset, errUnset]; try rfl)
  | extractvalue _ _ =>
    obtain ⟨hd, hnext, rs, hrel, hI⟩ := his; dsimp only
    exact sim_put_r hcfg hB hI hd hnext (by simp only [simState_opnds hcfg.state hrel, List.map_cons, List.map_nil, evalOpDet])
  | gep srcTy fl base idx pz =>
    obtain ⟨hd, hnext, rs, hrel, hI⟩ := his
    have hm : rs.map c.s.reg = Eval.fetch regs base :: (idx.map (Eval.fetch regs)).toList := by
      simpa [Array.toList_map] using simState_opnds hcfg.state hrel
    have hu_eq : (idx.map (Eval.fetch regs)).toList.any Eval.isUnset = (idx.map (Eval.fetch regs)).any Eval.isUnset := by simp
    have hp_eq : (idx.map (Eval.fetch regs)).toList.any Eval.isPoison = (idx.map (Eval.fetch regs)).any Eval.isPoison := by simp
    have hhp_eq : (idx.map (Eval.fetch regs)).toList.any Eval.hasPoison = (idx.map (Eval.fetch regs)).any Eval.hasPoison := by simp
    dsimp only
    by_cases hu : (Eval.isUnset (Eval.fetch regs base) || (idx.map (Eval.fetch regs)).any Eval.isUnset) = true
    · rw [ite_eq_left hu]
      exact sim_op_err hcfg hB hI hd hnext (by simp only [hm, evalOpDet, guardUnset, errUnset, hu_eq, hu, ↓reduceIte])
    · rw [ite_eq_right hu]
      by_cases hp : (Eval.isPoison (Eval.fetch regs base) || (idx.map (Eval.fetch regs)).any Eval.isPoison) = true
      · rw [ite_eq_left hp]
        exact sim_op_ok hcfg hB hI hd hnext (by simp only [hm, evalOpDet, guardUnset, hu_eq, hp_eq, hu, hp, Bool.false_eq_true, ↓reduceIte]; rfl)
      · rw [ite_eq_right hp]
        cases hb : Eval.fetch regs base
        case undef =>
          dsimp only; rw [hb] at hu hp
          by_cases hhp : (idx.map (Eval.fetch regs)).any Eval.hasPoison = true
          · rw [ite_eq_left hhp]
            exact sim_put_r hcfg hB hI hd hnext (by simp only [hm, evalOpDet, guardUnset, hu_eq, hp_eq, hhp_eq, hb, hu, hp, hhp, Array.toArray_toList, Bool.false_eq_true, ↓reduceIte]; rfl)
          · rw [ite_eq_right hhp]
            exact sim_op_ok hcfg hB hI hd hnext (by simp only [hm, evalOpDet, guardUnset, hu_eq, hp_eq, hhp_eq, hb, hu, hp, hhp, Bool.false_eq_true, ↓reduceIte]; rfl)
        all_goals
          dsimp only; rw [hb] at hu hp
          exact sim_put_r hcfg hB hI hd hnext (by simp only [hm, evalOpDet, guardUnset, hu_eq, hp_eq, hb, hu, hp, Array.toArray_toList, Bool.false_eq_true, ↓reduceIte]; rfl)
  | extractelement v ix pz =>
    obtain ⟨hd, hnext, rs, hrel, hI⟩ := his; have hm := simState_opnds hcfg.state hrel; dsimp only
    cases hv : Eval.fetch regs v
    case vec es =>
      cases hiv : Eval.fetch regs ix
      case poison => exact sim_op_ok hcfg hB hI hd hnext (by simp only [hm, List.map_cons, List.map_nil, evalOpDet, hv, hiv]; rfl)
      all_goals
        dsimp only; cases hi : Eval.indexOf (Eval.fetch regs ix) with
        | some k => rw [hiv] at hi; rw [hi]; exact sim_op_ok hcfg hB hI hd hnext (by simp only [hm, List.map_cons, List.map_nil, evalOpDet, hv, hiv, hi]; rfl)
        | none => rw [hiv] at hi; rw [hi]; exact sim_op_err hcfg hB hI hd hnext (by simp only [hm, List.map_cons, List.map_nil, evalOpDet, hv, hiv, hi])
    all_goals exact sim_op_err hcfg hB hI hd hnext (by simp only [hm, List.map_cons, List.map_nil, evalOpDet, hv])
  | insertelement v e ix pz =>
    obtain ⟨hd, hnext, rs, hrel, hI⟩ := his; have hm := simState_opnds hcfg.state hrel; dsimp only
    cases hun : (Eval.isUnset (Eval.fetch regs v) || Eval.isUnset (Eval.fetch regs e) || Eval.isUnset (Eval.fetch regs ix)) with
    | true => simp only [↓reduceIte]; exact sim_op_err hcfg hB hI hd hnext (by simp only [hm, List.map_cons, List.map_nil, evalOpDet, guardUnset, errUnset, hun, ↓reduceIte])
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hv : Eval.fetch regs v
      case vec es =>
        cases hiv : Eval.fetch regs ix
        case poison => rw [hv, hiv] at hun; exact sim_op_ok hcfg hB hI hd hnext (by simp only [hm, List.map_cons, List.map_nil, evalOpDet, guardUnset, hv, hiv, hun, Bool.false_eq_true, ↓reduceIte]; rfl)
        all_goals
          dsimp only; rw [hv, hiv] at hun; cases hi : Eval.indexOf (Eval.fetch regs ix) with
          | some k => rw [hiv] at hi; rw [hi]; exact sim_op_ok hcfg hB hI hd hnext (by simp only [hm, List.map_cons, List.map_nil, evalOpDet, guardUnset, hv, hiv, hun, hi, Bool.false_eq_true, ↓reduceIte]; rfl)
          | none => rw [hiv] at hi; rw [hi]; exact sim_op_err hcfg hB hI hd hnext (by simp only [hm, List.map_cons, List.map_nil, evalOpDet, guardUnset, hv, hiv, hun, hi, Bool.false_eq_true, ↓reduceIte])
      all_goals rw [hv] at hun; exact sim_op_err hcfg hB hI hd hnext (by simp only [hm, List.map_cons, List.map_nil, evalOpDet, guardUnset, hv, hun, Bool.false_eq_true, ↓reduceIte])
  | shufflevector x y mask ud =>
    obtain ⟨hd, hnext, rs, hrel, hI⟩ := his; have hm := simState_opnds hcfg.state hrel; dsimp only
    split
    · next as bs h1 h2 =>
      cases hs : Eval.shuffleVal as bs mask ud with
      | some v => exact sim_op_ok hcfg hB hI hd hnext (by simp only [hm, List.map_cons, List.map_nil, evalOpDet, h1, h2, hs]; rfl)
      | none => exact sim_op_err hcfg hB hI hd hnext (by simp only [hm, List.map_cons, List.map_nil, evalOpDet, h1, h2, hs])
    · next hnot =>
      exact sim_op_err hcfg hB hI hd hnext (by
        simp only [hm, List.map_cons, List.map_nil, evalOpDet]
        cases h1 : Eval.fetch regs x <;> cases h2 : Eval.fetch regs y <;> try rfl
        exact (hnot _ _ h1 h2).elim)
  | load ty a al =>
    obtain ⟨hd, hnext, ra, info, hra, hinfo, hfit, hI1, hI2⟩ := his
    exact sim_load_step hcfg hsh_false hB hd hnext hra hinfo hfit hI1 hI2
  | store ty v a al =>
    obtain ⟨hnext, rv, ra, info, hrv, hra, hinfo, hI1, hI2⟩ := his
    have h := sim_store_step (L := L) (ftz := ftz) (hook := hook) (acc := acc)
      hcfg hsh_false hfn_get hins_eq rfl hB hnext hrv hra hinfo hI1 hI2
    unfold Eval.step at h; simp only [hfn_get, hins_eq] at h; exact h
  | br e =>
    dsimp only; obtain ⟨hnone, tgt, hterm, hedge⟩ := his
    obtain ⟨c', hj, hcf⟩ := sim_jump_step hcfg hedge
    exact ⟨rfl, c', .inl (by simp [TaintNIFull.step, hB, hnone, hterm, hj]), hcf⟩
  | condbr cond te fe =>
    dsimp only; obtain ⟨hnone, rc, tt, tf, hrc, hterm, hte, hfe⟩ := his
    have hfc := simState_opnd hcfg.state hrc
    cases hc : Eval.fetch regs cond with
    | int _ b =>
      dsimp only; by_cases hb : (b &&& 1 != 0) = true
      · rw [ite_eq_left hb]; obtain ⟨c', hj, hcf⟩ := sim_jump_step hcfg hte
        exact ⟨rfl, c', .inl (by simp [TaintNIFull.step, hB, hnone, hterm, evalSem, evalTsel, hfc, hc, hb, hj]), hcf⟩
      · rw [ite_eq_right hb]; obtain ⟨c', hj, hcf⟩ := sim_jump_step hcfg hfe
        exact ⟨rfl, c', .inl (by simp [TaintNIFull.step, hB, hnone, hterm, evalSem, evalTsel, hfc, hc, hb, hj]), hcf⟩
    | _ =>
      dsimp only; rw [← hc, ← hfc]
      cases hu : Eval.isUnset (c.s.reg rc) <;>
        (simp only [Bool.false_eq_true, ↓reduceIte]; exact .inl ⟨c.b, c.i, .prim _, by
          rw [hfc, hc] at hu; simp [TaintNIFull.step, hB, hnone, hterm, evalSem, evalTsel, hfc, hc, hu]; rfl⟩)
  | switch cond dflt cases =>
    dsimp only; obtain ⟨hnone, rc, td, ts, hrc, hterm, hdflt, hlen, hcases⟩ := his
    have hfc := simState_opnd hcfg.state hrc
    have hsw : ∀ (b : UInt64), ∃ tgt c',
        (td :: ts)[(findValIdx b (cases.toList.map Prod.fst)).elim 0 (· + 1)]? = some tgt ∧
        TaintNIFull.jump (F := Fault) P c tgt = .next c' ∧
        SimCfg pm0 tfn f.nregs tmp loc consts
          ⟨ctx, tfn, ((cases.find? (·.1 == b)).elim dflt (·.2)).pc,
            Eval.applyMoves regs ((cases.find? (·.1 == b)).elim dflt (·.2)).moves,
            [], rdst, [], depth, steps + 1, notes, pend⟩ pm c' := fun b => by
      obtain ⟨tgt, htgt, hedge⟩ := switch_edgeMatch hdflt cases.toList ts b (by simpa using hlen)
        (fun k hk => by simpa using hcases k (by simpa using hk))
      obtain ⟨c', hj, hcf⟩ := sim_jump_step hcfg hedge
      exact ⟨tgt, c', htgt, hj, by rw [← Array.find?_toList]; exact hcf⟩
    cases hc : Eval.fetch regs cond with
    | int _ b =>
      dsimp only; obtain ⟨_, c', htgt, hj, hcf⟩ := hsw b
      exact ⟨rfl, c', .inl (by simp [TaintNIFull.step, hB, hnone, hterm, evalSem, evalTsel, hfc, hc, htgt, hj]), hcf⟩
    | wide _ lo hi =>
      dsimp only; by_cases hhi : (hi == 0) = true
      · rw [ite_eq_left hhi]; obtain ⟨_, c', htgt, hj, hcf⟩ := hsw lo
        exact ⟨rfl, c', .inl (by simp [TaintNIFull.step, hB, hnone, hterm, evalSem, evalTsel, hfc, hc, hhi, htgt, hj]), hcf⟩
      · rw [ite_eq_right hhi]; obtain ⟨c', hj, hcf⟩ := sim_jump_step hcfg hdflt
        exact ⟨rfl, c', .inl (by simp [TaintNIFull.step, hB, hnone, hterm, evalSem, evalTsel, hfc, hc, hhi, hj]), hcf⟩
    | _ =>
      dsimp only; rw [← hc, ← hfc]
      cases hu : Eval.isUnset (c.s.reg rc) <;>
        (simp only [Bool.false_eq_true, ↓reduceIte]; exact .inl ⟨c.b, c.i, .prim _, by
          rw [hfc, hc] at hu; simp [TaintNIFull.step, hB, hnone, hterm, evalSem, evalTsel, hfc, hc, hu]; rfl⟩)
  | ret rv =>
    dsimp only; obtain ⟨hnone, hterm⟩ := his
    cases rv with
    | none => simp [StepSimRes, TaintNIFull.step, hB, hnone, hterm]
    | some _ => simp only [RetDefined] at hret; simp [StepSimRes, Option.any, hret, TaintNIFull.step, hB, hnone, hterm]
  | fault flt =>
    dsimp only
    rcases his with ⟨rfl, hnone, hterm⟩ | ⟨d, hI⟩
    · exact .inl ⟨c.b, c.i, .unreachable, by simp [TaintNIFull.step, hB, hnone, hterm]⟩
    · exact .inl ⟨c.b, c.i, .prim flt, by simp [TaintNIFull.step, evalSem, hB, hI, evalOpDet]⟩
  | _ => exact his.elim

/-- **Multi-step concrete evaluator simulation.** -/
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
        | next _ _ _ =>
          rw [hst0] at hirr hrok'; simp only [Eval.Out.forget, Prod.mk.injEq] at hirr
          obtain ⟨-, rfl, rfl⟩ := hirr; exact hrok'
        | stop _ _ _ _ => rw [hst0] at hirr; simp [Eval.Out.forget] at hirr
      have hih := eval_run_reach L ftz p hook fi f P loc tmp consts pm0 hps n hcfg₁ hrok₁ hrun
      rw [hctx] at hih
      cases ev with
      | done _ => exact step12_reach h12 hih
      | fault _ _ => obtain ⟨b, i, flt, hr⟩ := hih; exact ⟨b, i, flt, step12_reach h12 hr⟩
      | _ => exact hih
    | stop _ _ _ _ =>
      rw [hst] at hsim hrun; cases hrun
      cases ev with
      | done _ => exact .done hsim
      | fault _ _ => exact fault12_reach hsim
      | _ => exact hsim

/-! ## End-to-end concrete noninterference (`eval_ni_bits`, `eval_ni_concrete`) -/

/-- **End-to-end noninterference for `evalSem` and `bitsMon`.** -/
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

/-- **Concrete evaluator noninterference.** -/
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
  | _ => exact hreach.elim

end AIRLean.Sem.EvalModel
