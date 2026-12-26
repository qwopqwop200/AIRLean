import AIRLean.Sem.Tensor
import AIRLean.Sem.TensorProof
import AIRLean.Sem.PackedFloat
import AIRLean.Prove.DagSem

namespace AIRLean.Prove.TensorBridge
open AIRLean.Symb AIRLean.Sem AIRLean.Sem.Tensor AIRLean.Sem.TensorProof AIRLean.Sem.PackedFloat AIRLean.Prove

inductive CoopMode where | apple9_8x8 | nax_16x16 (verified : Bool) deriving BEq, Repr, Inhabited

def CoopMode.ofLayoutMode : Tensor.LayoutMode → CoopMode
  | .tile8 => .apple9_8x8 | .tile16Nax => .nax_16x16 true | .unmeasuredNax => .nax_16x16 false

structure TileCoord where
  row : Nat
  col : Nat
  deriving BEq, DecidableEq, Repr, Inhabited

def resolveCoopCoord (mode : CoopMode) (lane elem : Nat) : Except String (Nat × Nat) :=
  match mode with
  | .apple9_8x8 =>
    if lane < 32 ∧ elem < 2 then let (fr, fc) := Tensor.frag lane; .ok (fr, fc + elem)
    else .error s!"apple9 8x8 coordinate out of range: lane={lane}, elem={elem}"
  | .nax_16x16 verified =>
    if !verified then .error "unverified NAX cooperative layout"
    else if lane < 32 ∧ elem < 8 then let (fr, fc) := Tensor.fragNax lane; .ok (fr + (elem / 4) * 8, fc + elem % 4)
    else .error s!"nax 16x16 coordinate out of range: lane={lane}, elem={elem}"

theorem resolveCoopCoord_nax_unverified_err (lane elem : Nat) :
    resolveCoopCoord (.nax_16x16 false) lane elem = .error "unverified NAX cooperative layout" := rfl

theorem resolveCoopCoord_apple9_bounds {lane elem : Nat} {rc : Nat × Nat} (h : resolveCoopCoord .apple9_8x8 lane elem = .ok rc) :
    lane < 32 ∧ elem < 2 ∧ rc.1 < 8 ∧ rc.2 < 8 := by
  simp only [resolveCoopCoord] at h; split at h
  · rename_i hc; simp only [Except.ok.injEq] at h; subst h; have hb := TensorProof.frag_bounds ⟨lane, hc.1⟩; dsimp only at hb; exact ⟨hc.1, hc.2, hb.1, by omega⟩
  · cases h

theorem resolveCoopCoord_nax_bounds {lane elem : Nat} {rc : Nat × Nat} (h : resolveCoopCoord (.nax_16x16 true) lane elem = .ok rc) :
    lane < 32 ∧ elem < 8 ∧ rc.1 < 16 ∧ rc.2 < 16 := by
  simp only [resolveCoopCoord, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h; split at h
  · rename_i hc; simp only [Except.ok.injEq] at h; subst h; have hb := TensorProof.fragNax_bounds ⟨lane, hc.1⟩; dsimp only at hb; exact ⟨hc.1, hc.2, by omega, by omega⟩
  · cases h

theorem resolveCoopCoord_apple9_injective {lane₁ lane₂ elem₁ elem₂ : Nat} {rc : Nat × Nat}
    (h₁ : resolveCoopCoord .apple9_8x8 lane₁ elem₁ = .ok rc) (h₂ : resolveCoopCoord .apple9_8x8 lane₂ elem₂ = .ok rc) :
    lane₁ = lane₂ ∧ elem₁ = elem₂ := by
  obtain ⟨hl₁, he₁, _, _⟩ := resolveCoopCoord_apple9_bounds h₁; obtain ⟨hl₂, he₂, _, _⟩ := resolveCoopCoord_apple9_bounds h₂
  simp only [resolveCoopCoord, hl₁, he₁, hl₂, he₂, and_self, ↓reduceIte, Except.ok.injEq] at h₁ h₂
  obtain ⟨hrow, hcol⟩ := Prod.mk.inj (h₁.trans h₂.symm)
  have hb₁ := TensorProof.frag_bounds ⟨lane₁, hl₁⟩; have hb₂ := TensorProof.frag_bounds ⟨lane₂, hl₂⟩; simp only at hb₁ hb₂
  have hfc : (Tensor.frag lane₁).2 = (Tensor.frag lane₂).2 := by omega
  exact ⟨congrArg Fin.val (TensorProof.frag_injective ⟨lane₁, hl₁⟩ ⟨lane₂, hl₂⟩ (Prod.ext hrow hfc)), by omega⟩

theorem resolveCoopCoord_nax_injective {lane₁ lane₂ elem₁ elem₂ : Nat} {rc : Nat × Nat}
    (h₁ : resolveCoopCoord (.nax_16x16 true) lane₁ elem₁ = .ok rc) (h₂ : resolveCoopCoord (.nax_16x16 true) lane₂ elem₂ = .ok rc) :
    lane₁ = lane₂ ∧ elem₁ = elem₂ := by
  obtain ⟨hl₁, he₁, _, _⟩ := resolveCoopCoord_nax_bounds h₁; obtain ⟨hl₂, he₂, _, _⟩ := resolveCoopCoord_nax_bounds h₂
  simp only [resolveCoopCoord, Bool.not_true, Bool.false_eq_true, hl₁, he₁, hl₂, he₂, and_self, ↓reduceIte, Except.ok.injEq] at h₁ h₂
  obtain ⟨hrow, hcol⟩ := Prod.mk.inj (h₁.trans h₂.symm)
  have hb₁ := TensorProof.fragNax_bounds ⟨lane₁, hl₁⟩; have hb₂ := TensorProof.fragNax_bounds ⟨lane₂, hl₂⟩; simp only at hb₁ hb₂
  have hfr : (Tensor.fragNax lane₁).1 = (Tensor.fragNax lane₂).1 := by omega
  have hfc : (Tensor.fragNax lane₁).2 = (Tensor.fragNax lane₂).2 := by omega
  exact ⟨congrArg Fin.val (TensorProof.fragNax_injective ⟨lane₁, hl₁⟩ ⟨lane₂, hl₂⟩ (Prod.ext hfr hfc)), by omega⟩

def tileIndex2d (row col : Nat) (trans : Bool) : List Nat := if trans then [row, col] else [col, row]

def inBoundsB : List Nat → List Nat → Bool
  | [], [] => true | i :: is, e :: es => decide (i < e) && inBoundsB is es | _, _ => false

theorem inBoundsB_iff : ∀ {idx ext : List Nat}, inBoundsB idx ext = true ↔ TensorProof.InBounds idx ext
  | [], [] | [], _ :: _ | _ :: _, [] => by simp [inBoundsB, TensorProof.InBounds]
  | i :: is, e :: es => by
    simp only [inBoundsB, TensorProof.InBounds, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, inBoundsB_iff.mp h2⟩, fun ⟨h1, h2⟩ => ⟨h1, inBoundsB_iff.mpr h2⟩⟩

structure TileSlice where
  space : Nat := 1
  alloc : Nat := 0
  baseByte : Nat := 0
  layout : TensorProof.TensorLayout
  dt : Tensor.DT := .f32
  trans : Bool := false
  row0 : Nat := 0
  col0 : Nat := 0
  deriving Repr, Inhabited

def loadBytesLE (d : Dag) (l : Group.Loc) : Nat → Dag × Arg
  | 0 => (d, .imm 0) | 1 => d.inputByte l
  | n + 1 => let (d, lo) := loadBytesLE d l n; let (d, hi) := d.inputByte (l.add n); d.concat 8 (8 * (n + 1)) hi lo

def promoteTileElemF32 (d : Dag) (dt : Tensor.DT) (raw : Arg) : Dag × Arg :=
  match dt with | .f16 => d.opaque (.mmaCvtF32 .half) raw | .bf16 => d.opaque (.mmaCvtF32 .bfloat) raw | _ => (d, raw)

def symTileBoundsObl (d : Dag) (eoff : Arg) (span : Nat) : Dag × Arg := d.cmp .ult 64 eoff (.imm span)

structure TileLoadResult where
  dag : Dag
  elems : Array (Array Arg)
  boundsObl : Arg
  deriving Inhabited

def symTileLoad (d : Dag) (s : TileSlice) (rows cols : Nat) (promoteF32 : Bool := true) : TileLoadResult :=
  let span := TensorProof.spanFrom 1 s.layout.ext s.layout.strides
  let (dFinal, mat, oblFinal) := (List.range rows).foldl (fun (d, rowsAcc, obl) r =>
    let (d, rowElems, obl) := (List.range cols).foldl (fun (d, colAcc, obl) c =>
      let idx := tileIndex2d (s.row0 + r) (s.col0 + c) s.trans
      let eoff := TensorProof.elemOff idx s.layout.strides
      let (d, cellObl) := if inBoundsB idx s.layout.ext then symTileBoundsObl d (.imm eoff) span else (d, .imm 0)
      let (d, obl) := d.and1 obl cellObl
      let (d, raw) := loadBytesLE d { space := s.space, alloc := s.alloc, off := s.baseByte + TensorProof.elemByteOff s.dt eoff } s.dt.size
      let (d, val) := if promoteF32 then promoteTileElemF32 d s.dt raw else (d, raw)
      (d, colAcc.push val, obl)) (d, #[], obl)
    (d, rowsAcc.push rowElems, obl)) (d, #[], .imm 1)
  { dag := dFinal, elems := mat, boundsObl := oblFinal }

structure MatmulTileResult where
  dag : Dag
  out : Array (Array Arg)
  boundsObl : Arg
  deriving Inhabited

def symMatmul2dCore (d : Dag) (M N K : Nat) (A B : Array (Array Arg)) (C : Option (Array (Array Arg)) := none)
    (ftz : Bool := true) (useMmaFma : Bool := true) : Dag × Array (Array Arg) :=
  let op : Opq := if useMmaFma then .mmaFma32 ftz else .fma .float ftz
  (List.range M).foldl (fun (d, outRows) i =>
    let (d, rowOut) := (List.range N).foldl (fun (d, rowAcc) j =>
      let acc0 : Arg := match C with | some cMat => (cMat.getD i #[]).getD j (.imm 0) | none => .imm 0
      let (d, acc) := (List.range K).foldl (fun (d, acc) k => d.opaque op ((A.getD i #[]).getD k (.imm 0)) ((B.getD k #[]).getD j (.imm 0)) acc) (d, acc0)
      (d, rowAcc.push acc)) (d, #[])
    (d, outRows.push rowOut)) (d, #[])

def symMatmul2dTile (d : Dag) (M N K : Nat) (sliceA sliceB : TileSlice) (sliceC : Option TileSlice := none)
    (ftz : Bool := true) (useMmaFma : Bool := true) : MatmulTileResult :=
  let resA := symTileLoad d sliceA M K true; let resB := symTileLoad resA.dag sliceB K N true
  let (d3, matC, oblC) := match sliceC with | some sc => let resC := symTileLoad resB.dag sc M N true; (resC.dag, some resC.elems, resC.boundsObl) | none => (resB.dag, none, .imm 1)
  let (d4, oblAB) := d3.and1 resA.boundsObl resB.boundsObl; let (d5, boundsObl) := d4.and1 oblAB oblC
  let (d6, out) := symMatmul2dCore d5 M N K resA.elems resB.elems matC ftz useMmaFma
  { dag := d6, out, boundsObl }

def symMatmul2dTileCoop (mode : CoopMode) (d : Dag) (M N K : Nat) (sliceA sliceB : TileSlice) (sliceC : Option TileSlice := none)
    (ftz : Bool := true) (useMmaFma : Bool := true) : Except String MatmulTileResult :=
  match mode with | .nax_16x16 false => .error "unverified NAX cooperative layout" | _ => .ok (symMatmul2dTile d M N K sliceA sliceB sliceC ftz useMmaFma)

def CoopMode.isNax : CoopMode → Bool | .apple9_8x8 => false | .nax_16x16 _ => true

def matmulExactOk (nax : Bool) (lt rt dt : Tensor.DT) : Bool := (Tensor.exactTypesFor nax).contains (lt, rt, dt)

def symMatmul2dTileChecked (nax : Bool) (d : Dag) (M N K : Nat) (sliceA sliceB : TileSlice) (sliceC : Option TileSlice := none)
    (dstDt : Tensor.DT := (sliceC.map (·.dt)).getD .f32) (ftz : Bool := true) (useMmaFma : Bool := true) : Except String MatmulTileResult :=
  if !matmulExactOk nax sliceA.dt sliceB.dt dstDt then .error "non-bit-exact matmul2d types for hardware profile"
  else .ok (symMatmul2dTile d M N K sliceA sliceB sliceC ftz useMmaFma)

def symMatmul2dTileCoopChecked (mode : CoopMode) (d : Dag) (M N K : Nat) (sliceA sliceB : TileSlice) (sliceC : Option TileSlice := none)
    (dstDt : Tensor.DT := (sliceC.map (·.dt)).getD .f32) (nax : Bool := mode.isNax) (ftz : Bool := true) (useMmaFma : Bool := true) : Except String MatmulTileResult :=
  match mode with
  | .nax_16x16 false => .error "unverified NAX cooperative layout"
  | _ => symMatmul2dTileChecked (nax || mode.isNax) d M N K sliceA sliceB sliceC dstDt ftz useMmaFma

theorem symMatmul2dTileChecked_err_of_not_exact (nax : Bool) (d : Dag) (M N K : Nat) (sliceA sliceB : TileSlice) (sliceC : Option TileSlice)
    (dstDt : Tensor.DT) (ftz useMmaFma : Bool) (hbad : matmulExactOk nax sliceA.dt sliceB.dt dstDt = false) :
    symMatmul2dTileChecked nax d M N K sliceA sliceB sliceC dstDt ftz useMmaFma = .error "non-bit-exact matmul2d types for hardware profile" := by
  simp [symMatmul2dTileChecked, hbad]

theorem symMatmul2dTileChecked_nax_half_err (d : Dag) (M N K : Nat) (sliceA sliceB : TileSlice) (sliceC : Option TileSlice)
    (dstDt : Tensor.DT) (ftz useMmaFma : Bool) (hA : sliceA.dt = .f16) (hB : sliceB.dt = .f16) (hD : dstDt = .f32 ∨ dstDt = .f16) :
    symMatmul2dTileChecked true d M N K sliceA sliceB sliceC dstDt ftz useMmaFma = .error "non-bit-exact matmul2d types for hardware profile" :=
  symMatmul2dTileChecked_err_of_not_exact true d M N K sliceA sliceB sliceC dstDt ftz useMmaFma (by rcases hD with rfl | rfl <;> rw [hA, hB] <;> rfl)

theorem symMatmul2dTileChecked_nax_bf16_f32_err (d : Dag) (M N K : Nat) (sliceA sliceB : TileSlice) (sliceC : Option TileSlice)
    (ftz useMmaFma : Bool) (hA : sliceA.dt = .bf16) (hB : sliceB.dt = .bf16) :
    symMatmul2dTileChecked true d M N K sliceA sliceB sliceC .f32 ftz useMmaFma = .error "non-bit-exact matmul2d types for hardware profile" :=
  symMatmul2dTileChecked_err_of_not_exact true d M N K sliceA sliceB sliceC .f32 ftz useMmaFma (by rw [hA, hB]; rfl)

theorem symMatmul2dTileChecked_packed_err (nax : Bool) (d : Dag) (M N K : Nat) (sliceA sliceB : TileSlice) (sliceC : Option TileSlice)
    (dstDt : Tensor.DT) (ftz useMmaFma : Bool) (hPacked : sliceA.dt.isPackedFloat = true) :
    symMatmul2dTileChecked nax d M N K sliceA sliceB sliceC dstDt ftz useMmaFma = .error "non-bit-exact matmul2d types for hardware profile" :=
  symMatmul2dTileChecked_err_of_not_exact nax d M N K sliceA sliceB sliceC dstDt ftz useMmaFma (by
    cases hdt : sliceA.dt <;> rw [hdt] at hPacked
    all_goals try exact absurd hPacked (by decide)
    all_goals cases nax <;> rfl)

theorem symMatmul2dTileChecked_exact_ok (nax : Bool) (d : Dag) (M N K : Nat) (sliceA sliceB : TileSlice) (sliceC : Option TileSlice)
    (dstDt : Tensor.DT) (ftz useMmaFma : Bool) (hok : matmulExactOk nax sliceA.dt sliceB.dt dstDt = true) :
    symMatmul2dTileChecked nax d M N K sliceA sliceB sliceC dstDt ftz useMmaFma = .ok (symMatmul2dTile d M N K sliceA sliceB sliceC ftz useMmaFma) := by
  simp [symMatmul2dTileChecked, hok]

theorem symMatmul2dTileCoopChecked_nax_unverified_err (d : Dag) (M N K : Nat) (sliceA sliceB : TileSlice) (sliceC : Option TileSlice)
    (dstDt : Tensor.DT) (nax ftz useMmaFma : Bool) :
    symMatmul2dTileCoopChecked (.nax_16x16 false) d M N K sliceA sliceB sliceC dstDt nax ftz useMmaFma = .error "unverified NAX cooperative layout" := rfl

theorem symMatmul2dTileCoopChecked_exact_ok (mode : CoopMode) (d : Dag) (M N K : Nat) (sliceA sliceB : TileSlice) (sliceC : Option TileSlice)
    (dstDt : Tensor.DT) (nax ftz useMmaFma : Bool) (hmode : mode ≠ .nax_16x16 false)
    (hok : matmulExactOk (nax || mode.isNax) sliceA.dt sliceB.dt dstDt = true) :
    symMatmul2dTileCoopChecked mode d M N K sliceA sliceB sliceC dstDt nax ftz useMmaFma = .ok (symMatmul2dTile d M N K sliceA sliceB sliceC ftz useMmaFma) := by
  cases mode with
  | apple9_8x8 => exact symMatmul2dTileChecked_exact_ok _ d M N K sliceA sliceB sliceC dstDt ftz useMmaFma hok
  | nax_16x16 v =>
    cases v
    · exact absurd rfl hmode
    · exact symMatmul2dTileChecked_exact_ok _ d M N K sliceA sliceB sliceC dstDt ftz useMmaFma hok

theorem tileLayout_elemOff_lt_span {L : TensorProof.TensorLayout} {row col : Nat} {trans : Bool}
    (hstr : TensorProof.PositiveStrided L.ext L.strides) (hb : TensorProof.InBounds (tileIndex2d row col trans) L.ext) :
    TensorProof.elemOff (tileIndex2d row col trans) L.strides < TensorProof.spanFrom 1 L.ext L.strides :=
  TensorProof.elemOff_lt_span hstr hb

@[inline] def decodeUE8M0 (b : UInt8) : UInt64 := PackedFloat.fp8UE8M0ToF32 b
@[inline] def decodeFP4E2M1 (nib : UInt8) : UInt64 := PackedFloat.fp4E2M1ToF32 nib
@[inline] def decodeFP8E4M3 (b : UInt8) : UInt64 := PackedFloat.fp8E4M3ToF32 b
@[inline] def decodeFP8E5M2 (b : UInt8) : UInt64 := PackedFloat.fp8E5M2ToF32 b

def decodePackedF32 (fmt : PackedFloat.PackedFmt) (raw : UInt8) : UInt64 :=
  match fmt with | .ue8m0 => decodeUE8M0 raw | .e2m1 => decodeFP4E2M1 raw | .e4m3 => decodeFP8E4M3 raw | .e5m2 => decodeFP8E5M2 raw

def symDecodeBlockScaled (d : Dag) (fmt : PackedFloat.PackedFmt) (elemRaw scaleRaw : UInt8) (ftz : Bool := true) : Dag × Arg :=
  d.opaque (.fbin .mul .float ftz) (.imm (decodePackedF32 fmt elemRaw).toNat) (.imm (decodeUE8M0 scaleRaw).toNat)

def scaleReplicaOblsAux (d : Dag) (r0 : Arg) (w : Nat) (acc : Arg) : List Arg → Dag × Arg
  | [] => (d, acc) | r :: rs => let (d1, eqr) := d.eq w r0 r; let (d2, acc1) := d1.and1 acc eqr; scaleReplicaOblsAux d2 r0 w acc1 rs

def scaleReplicaObls (d : Dag) (replicas : List Arg) (w : Nat) : Dag × Arg :=
  match replicas with | [] => (d, .imm 1) | r0 :: rest => scaleReplicaOblsAux d r0 w (.imm 1) rest

private theorem scaleReplicaOblsAux_same_dag (d : Dag) (x : Arg) (w : Nat) :
    ∀ rs : List Arg, (∀ r ∈ rs, r = x) → scaleReplicaOblsAux d x w (.imm 1) rs = (d, .imm 1)
  | [], _ => rfl
  | r :: rs, hall => by
    rw [hall r (List.mem_cons_self ..)]; simp only [scaleReplicaOblsAux, Dag.eq, beq_self_eq_true, ↓reduceIte, Dag.and1]
    exact scaleReplicaOblsAux_same_dag d x w rs (fun r' hm => hall r' (List.mem_cons_of_mem _ hm))

theorem scaleReplicaObls_same_dag (d : Dag) (x : Arg) (replicas : List Arg) (w : Nat) (hall : ∀ r ∈ replicas, r = x) :
    scaleReplicaObls d replicas w = (d, .imm 1) := by
  cases replicas with | nil => rfl | cons r0 rest => rw [hall r0 (List.mem_cons_self ..)]; exact scaleReplicaOblsAux_same_dag d x w rest (fun r hm => hall r (List.mem_cons_of_mem _ hm))

private theorem scaleReplicaOblsAux_spec (r0 : Arg) (w : Nat) :
    ∀ (rs : List Arg) (d : Dag) (acc : Arg) (d' : Dag) (obl : Arg), scaleReplicaOblsAux d r0 w acc rs = (d', obl) →
      d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf → (holds V obl ↔ holds V acc ∧ ∀ r ∈ rs, r.val V w = r0.val V w)
  | [], d, acc, d', obl, h => by simp only [scaleReplicaOblsAux, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨Dag.Sub.refl _, fun _ _ _ _ => by simp⟩
  | r :: rs, d, acc, d', obl, h => by
    simp only [scaleReplicaOblsAux] at h
    rcases heq : d.eq w r0 r with ⟨d1, eqr⟩; rw [heq] at h; rcases hand : d1.and1 acc eqr with ⟨d2, acc1⟩; rw [hand] at h
    obtain ⟨hs1, hv1⟩ := eq_val heq; obtain ⟨hs2, hv2⟩ := and1_val hand; obtain ⟨hs3, hv3⟩ := scaleReplicaOblsAux_spec r0 w rs d2 acc1 d' obl h
    refine ⟨hs1.trans (hs2.trans hs3), fun V m0 mf hc => ?_⟩
    rw [hv3 V m0 mf hc, hv2 V m0 mf (hc.mono hs3), hv1 V m0 mf ((hc.mono hs3).mono hs2)]; simp only [List.forall_mem_cons]
    exact ⟨fun ⟨⟨hacc, he⟩, hrest⟩ => ⟨hacc, he.symm, hrest⟩, fun ⟨hacc, he, hrest⟩ => ⟨⟨hacc, he.symm⟩, hrest⟩⟩

theorem scaleReplicaObls_spec {d d' : Dag} {replicas : List Arg} {w : Nat} {obl : Arg} (h : scaleReplicaObls d replicas w = (d', obl)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf → (holds V obl ↔ ∀ r ∈ replicas, r.val V w = (replicas.head!).val V w) := by
  cases replicas with
  | nil => simp only [scaleReplicaObls, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨Dag.Sub.refl _, fun _ _ _ _ => by simp [holds_imm]⟩
  | cons r0 rest =>
    simp only [scaleReplicaObls] at h; obtain ⟨hsub, hiff⟩ := scaleReplicaOblsAux_spec r0 w rest d (.imm 1) d' obl h
    exact ⟨hsub, fun V m0 mf hc => by rw [hiff V m0 mf hc]; simp only [holds_imm, List.head!, List.forall_mem_cons, true_and]⟩

theorem scaleReplicaObls_sound {d d' : Dag} {replicas : List Arg} {w : Nat} {obl : Arg} (h : scaleReplicaObls d replicas w = (d', obl))
    {V : Nat → PBV} {m0 mf : Group.Loc → UInt8} (hc : d'.Cons V m0 mf) (hhold : holds V obl) :
    ∀ r ∈ replicas, r.val V w = (replicas.head!).val V w := ((scaleReplicaObls_spec h).2 V m0 mf hc).mp hhold

end AIRLean.Prove.TensorBridge
