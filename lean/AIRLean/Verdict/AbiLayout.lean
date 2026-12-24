import AIRLean.Sem.Layout

/-!
# Host-vs-AIR Struct ABI Equivalence Verifier

Compares host-side struct layouts (C, C++, Swift, Rust, MSL `float3` 16B vs 12B, `bool` 4B vs 1B)
against compiled AIR `Ty.struct` layouts computed via `AIRLean.Sem.Layout` (`Layout.info`,
`Layout.fieldOffsets`, `structLayout`, `struct_field_fits`).

## Zero-FP Invariant
Dead or unused trailing fields (`HostField.isDead = true`) never trigger field or stride
mismatches. Every reported `AbiMismatch` corresponds to a concrete discrepancy on a live field
or a live-struct array stride.

## Proved Theorems
* `airStructFromLayout_fields_fit`: every field of an AIR struct computed from `Layout` fits
  within the struct's size (`AIRLean.Sem.struct_field_fits`).
* `checkStructAbi_sound`: every mismatch returned by `checkStructAbi` witnesses an actual live
  field offset/size/align discrepancy or a non-dead-trailing struct stride skew.
* `checkStructAbi_reflexive`: comparing any `HostStruct` against its identical AIR projection
  produces zero mismatches.
* `dead_trailing_fields_never_mismatch`: dead fields never emit field mismatches, and trailing
  dead fields suppress stride skew.
* `checkStructAbiAll_sound`: batch verification soundness across multiple struct pairs.
-/

namespace AIRLean.Verdict.AbiLayout
open AIRLean.IR AIRLean.Sem

/-- A single field in a host-language struct layout (C/C++/Swift/Rust). -/
structure HostField where
  name : String
  offset : Nat
  size : Nat
  align : Nat
  isDead : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- Complete host-language struct layout descriptor. -/
structure HostStruct where
  name : String
  fields : List HostField
  size : Nat
  align : Nat
  stride : Nat := size
  deriving Repr, DecidableEq, Inhabited

/-- A single field in a compiled AIR struct layout. -/
structure AirFieldLayout where
  index : Nat
  offset : Nat
  size : Nat
  align : Nat
  alloc : Nat
  deriving Repr, DecidableEq, Inhabited

/-- Complete AIR struct layout computed from `AIRLean.Sem.Layout`. -/
structure AirStructLayout where
  name : String
  fields : List AirFieldLayout
  size : Nat
  align : Nat
  alloc : Nat
  packed : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- Concrete ABI mismatch witness between a host struct and its AIR counterpart. -/
inductive AbiMismatch where
  | fieldOffsetDrift (fieldName : String) (fieldIndex : Nat) (hostOffset : Nat) (airOffset : Nat)
  | strideSkew (structName : String) (hostStride : Nat) (airStride : Nat)
  | sizeMismatch (fieldName : String) (fieldIndex : Nat) (hostSize : Nat) (airSize : Nat)
  | alignMismatch (fieldName : String) (fieldIndex : Nat) (hostAlign : Nat) (airAlign : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- Zip field layouts with their offsets and 0-based indices. -/
def zipAirFields (idx : Nat) : List Info → List Nat → List AirFieldLayout
  | [], _ => []
  | _, [] => []
  | info :: is, off :: os =>
    { index := idx, offset := off, size := info.size, align := info.align, alloc := info.alloc } ::
      zipAirFields (idx + 1) is os

/-- Build an `AirStructLayout` directly from `AIRLean.Sem.Layout` (`Layout.info`, `structLayout`). -/
def airStructFromLayout (L : Layout) (name : String) (fieldTys : List Ty) (packed : Bool := false) :
    R AirStructLayout :=
  match fieldTys.mapM L.info with
  | .error e => .error e
  | .ok infos =>
    let (stInfo, offs) := structLayout packed infos
    .ok {
      name := name
      fields := zipAirFields 0 infos offs
      size := stInfo.size
      align := stInfo.align
      alloc := stInfo.alloc
      packed := packed
    }

/-- Build an `AirStructLayout` from a `Ty.struct` (resolving named types through `L`). -/
def airStructFromTy (L : Layout) (name : String) (ty : Ty) : R AirStructLayout :=
  match L.resolve ty with
  | .struct fs packed => airStructFromLayout L name fs packed
  | other => .error (.unsupported s!"expected struct type for ABI check, got {repr other}")

/-- True when the final field in the host struct is marked dead/unused. -/
def hasDeadTrailing (fs : List HostField) : Bool :=
  match fs.reverse with
  | f :: _ => f.isDead
  | [] => false

/-- Check a single host field against its AIR field counterpart. Dead fields never emit mismatches. -/
def checkFieldAbi (idx : Nat) (hf : HostField) (af : AirFieldLayout) : List AbiMismatch :=
  if hf.isDead then
    []
  else
    let mOff := if hf.offset != af.offset then [.fieldOffsetDrift hf.name idx hf.offset af.offset] else []
    let mSize := if hf.size != af.size then [.sizeMismatch hf.name idx hf.size af.size] else []
    let mAlign := if hf.align != af.align then [.alignMismatch hf.name idx hf.align af.align] else []
    mOff ++ mSize ++ mAlign

/-- Compare host and AIR field lists element-by-element starting at index `idx`. -/
def checkFieldsAbi (idx : Nat) : List HostField → List AirFieldLayout → List AbiMismatch
  | [], _ => []
  | _, [] => []
  | hf :: hfs, af :: afs => checkFieldAbi idx hf af ++ checkFieldsAbi (idx + 1) hfs afs

/-- Decidable host-vs-AIR struct ABI checker.
Dead fields are skipped, and trailing dead fields suppress stride-skew reporting so unused
trailing padding/fields never cause false positives. -/
def checkStructAbi (hs : HostStruct) (air : AirStructLayout) : List AbiMismatch :=
  let fieldMismatches := checkFieldsAbi 0 hs.fields air.fields
  let hasLive := hs.fields.any (fun f => !f.isDead)
  let strideMismatches :=
    if hasLive && !hasDeadTrailing hs.fields && hs.stride != air.alloc then
      [.strideSkew hs.name hs.stride air.alloc]
    else
      []
  fieldMismatches ++ strideMismatches

/-- Batch ABI checker across multiple `(HostStruct, AirStructLayout)` pairs. -/
def checkStructAbiAll (pairs : List (HostStruct × AirStructLayout)) : List (String × AbiMismatch) :=
  pairs.flatMap fun (hs, air) => (checkStructAbi hs air).map fun m => (hs.name, m)

/-- Construct the identical AIR layout projection of a `HostStruct` (for reflexivity). -/
def airLayoutOfHost (hs : HostStruct) : AirStructLayout :=
  let fields := hs.fields.zipIdx.map fun (hf, i) =>
    { index := i, offset := hf.offset, size := hf.size, align := hf.align, alloc := hf.size }
  { name := hs.name, fields := fields, size := hs.size, align := hs.align, alloc := hs.stride, packed := false }

/-! ## Soundness & Layout Proofs -/

/-- Semantic meaning of an `AbiMismatch`: every reported mismatch witnesses a real live discrepancy. -/
def AbiMismatchHolds (hs : HostStruct) (air : AirStructLayout) : AbiMismatch → Prop
  | .fieldOffsetDrift fname idx ho ao =>
    ∃ hf af, hs.fields[idx]? = some hf ∧ air.fields[idx]? = some af ∧
      hf.isDead = false ∧ hf.name = fname ∧ hf.offset = ho ∧ af.offset = ao ∧ ho ≠ ao
  | .sizeMismatch fname idx hsz asz =>
    ∃ hf af, hs.fields[idx]? = some hf ∧ air.fields[idx]? = some af ∧
      hf.isDead = false ∧ hf.name = fname ∧ hf.size = hsz ∧ af.size = asz ∧ hsz ≠ asz
  | .alignMismatch fname idx hal aal =>
    ∃ hf af, hs.fields[idx]? = some hf ∧ air.fields[idx]? = some af ∧
      hf.isDead = false ∧ hf.name = fname ∧ hf.align = hal ∧ af.align = aal ∧ hal ≠ aal
  | .strideSkew sname hst ast =>
    hs.name = sname ∧ hs.stride = hst ∧ air.alloc = ast ∧ hst ≠ ast ∧
      hasDeadTrailing hs.fields = false ∧ ∃ hf ∈ hs.fields, hf.isDead = false

private theorem zipAirFields_getElem? (idx : Nat) :
    ∀ (infos : List Info) (offs : List Nat) (k : Nat),
      infos.length = offs.length →
      (hk : k < infos.length) →
      ∃ off, offs[k]? = some off ∧
        (zipAirFields idx infos offs)[k]? =
          some { index := idx + k, offset := off, size := infos[k].size,
                 align := infos[k].align, alloc := infos[k].alloc }
  | [], _, _, _, hk => by simp at hk
  | _ :: _, [], _, hlen, _ => by simp at hlen
  | info :: is, off :: os, 0, _, _ => by
    refine ⟨off, rfl, ?_⟩
    simp [zipAirFields]
  | info :: is, off :: os, k + 1, hlen, hk => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    have hk' : k < is.length := by simpa using hk
    obtain ⟨off', hoff', hzip⟩ := zipAirFields_getElem? (idx + 1) is os k hlen hk'
    refine ⟨off', hoff', ?_⟩
    simp only [zipAirFields, List.getElem?_cons_succ, List.getElem_cons_succ]
    have hadd : idx + 1 + k = idx + (k + 1) := by omega
    rw [hadd] at hzip
    exact hzip

private theorem zipAirFields_length (idx : Nat) :
    ∀ (infos : List Info) (offs : List Nat),
      infos.length = offs.length →
      (zipAirFields idx infos offs).length = infos.length
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | _ :: is, _ :: os, h => by
    simp only [zipAirFields, List.length_cons] at *
    exact congrArg Nat.succ (zipAirFields_length (idx + 1) is os (by omega))

/-- Every field in an `AirStructLayout` built via `airStructFromLayout` fits within the struct size,
directly leveraging `AIRLean.Sem.struct_field_fits`. -/
theorem airStructFromLayout_fields_fit (L : Layout) (name : String) (tys : List Ty) (packed : Bool)
    (air : AirStructLayout) (h : airStructFromLayout L name tys packed = .ok air) :
    ∀ i (hi : i < air.fields.length),
      air.fields[i].offset + air.fields[i].alloc ≤ air.size := by
  unfold airStructFromLayout at h
  cases hm : tys.mapM L.info with
  | error e => simp [hm] at h
  | ok infos =>
    simp only [hm, Except.ok.injEq] at h
    subst h
    have hspec := structGo_spec packed infos 0 1
    have hlen : infos.length = (structLayout packed infos).2.length := by
      simp only [structLayout]
      exact hspec.2.2.1.symm
    have hzlen : (zipAirFields 0 infos (structLayout packed infos).2).length = infos.length :=
      zipAirFields_length 0 infos (structLayout packed infos).2 hlen
    intro i hi
    have hi' : i < infos.length := by simpa [hzlen] using hi
    obtain ⟨off1, hoff1, hfit⟩ := struct_field_fits packed infos i hi'
    obtain ⟨off2, hoff2, hzip⟩ := zipAirFields_getElem? 0 infos (structLayout packed infos).2 i hlen hi'
    rw [hoff1] at hoff2
    injection hoff2 with hoffEq
    subst hoffEq
    have hget : (zipAirFields 0 infos (structLayout packed infos).2)[i] =
        { index := 0 + i, offset := off1, size := infos[i].size,
          align := infos[i].align, alloc := infos[i].alloc } := by
      have hsome : (zipAirFields 0 infos (structLayout packed infos).2)[i]? =
          some (zipAirFields 0 infos (structLayout packed infos).2)[i] := List.getElem?_eq_getElem hi
      rw [hsome] at hzip
      injection hzip
    rw [hget]
    exact hfit

private theorem checkFieldAbi_sound (idx : Nat) (hf : HostField) (af : AirFieldLayout)
    (m : AbiMismatch) (hm : m ∈ checkFieldAbi idx hf af) :
    hf.isDead = false ∧
    (match m with
     | .fieldOffsetDrift fname i ho ao =>
       fname = hf.name ∧ i = idx ∧ ho = hf.offset ∧ ao = af.offset ∧ ho ≠ ao
     | .sizeMismatch fname i hsz asz =>
       fname = hf.name ∧ i = idx ∧ hsz = hf.size ∧ asz = af.size ∧ hsz ≠ asz
     | .alignMismatch fname i hal aal =>
       fname = hf.name ∧ i = idx ∧ hal = hf.align ∧ aal = af.align ∧ hal ≠ aal
     | .strideSkew .. => False) := by
  unfold checkFieldAbi at hm
  cases hd : hf.isDead with
  | true => simp [hd] at hm
  | false =>
    simp only [hd, Bool.false_eq_true, ↓reduceIte, List.mem_append] at hm
    refine ⟨rfl, ?_⟩
    rcases hm with (hmOff | hmSize) | hmAlign
    · split at hmOff
      · rename_i hne
        simp only [List.mem_singleton] at hmOff
        subst hmOff
        simp only [bne_iff_ne] at hne
        exact ⟨rfl, rfl, rfl, rfl, hne⟩
      · simp at hmOff
    · split at hmSize
      · rename_i hne
        simp only [List.mem_singleton] at hmSize
        subst hmSize
        simp only [bne_iff_ne] at hne
        exact ⟨rfl, rfl, rfl, rfl, hne⟩
      · simp at hmSize
    · split at hmAlign
      · rename_i hne
        simp only [List.mem_singleton] at hmAlign
        subst hmAlign
        simp only [bne_iff_ne] at hne
        exact ⟨rfl, rfl, rfl, rfl, hne⟩
      · simp at hmAlign

private theorem checkFieldsAbi_sound :
    ∀ (idx : Nat) (hfs : List HostField) (afs : List AirFieldLayout) (m : AbiMismatch),
      m ∈ checkFieldsAbi idx hfs afs →
      ∃ k hf af, hfs[k]? = some hf ∧ afs[k]? = some af ∧ hf.isDead = false ∧
        (match m with
         | .fieldOffsetDrift fname i ho ao =>
           i = idx + k ∧ fname = hf.name ∧ ho = hf.offset ∧ ao = af.offset ∧ ho ≠ ao
         | .sizeMismatch fname i hsz asz =>
           i = idx + k ∧ fname = hf.name ∧ hsz = hf.size ∧ asz = af.size ∧ hsz ≠ asz
         | .alignMismatch fname i hal aal =>
           i = idx + k ∧ fname = hf.name ∧ hal = hf.align ∧ aal = af.align ∧ hal ≠ aal
         | .strideSkew .. => False)
  | _, [], _, _, hm => by simp [checkFieldsAbi] at hm
  | _, _ :: _, [], _, hm => by simp [checkFieldsAbi] at hm
  | idx, hf :: hfs, af :: afs, m, hm => by
    simp only [checkFieldsAbi, List.mem_append] at hm
    rcases hm with hmHead | hmTail
    · obtain ⟨hlive, hprop⟩ := checkFieldAbi_sound idx hf af m hmHead
      refine ⟨0, hf, af, rfl, rfl, hlive, ?_⟩
      cases m with
      | fieldOffsetDrift fname i ho ao =>
        rcases hprop with ⟨rfl, rfl, rfl, rfl, hne⟩
        exact ⟨by omega, rfl, rfl, rfl, hne⟩
      | sizeMismatch fname i hsz asz =>
        rcases hprop with ⟨rfl, rfl, rfl, rfl, hne⟩
        exact ⟨by omega, rfl, rfl, rfl, hne⟩
      | alignMismatch fname i hal aal =>
        rcases hprop with ⟨rfl, rfl, rfl, rfl, hne⟩
        exact ⟨by omega, rfl, rfl, rfl, hne⟩
      | strideSkew _ _ _ => exact hprop.elim
    · obtain ⟨k, hf', af', hh, ha, hlive, hprop⟩ := checkFieldsAbi_sound (idx + 1) hfs afs m hmTail
      refine ⟨k + 1, hf', af', by simpa using hh, by simpa using ha, hlive, ?_⟩
      cases m with
      | fieldOffsetDrift fname i ho ao =>
        rcases hprop with ⟨hi, rfl, rfl, rfl, hne⟩
        exact ⟨by omega, rfl, rfl, rfl, hne⟩
      | sizeMismatch fname i hsz asz =>
        rcases hprop with ⟨hi, rfl, rfl, rfl, hne⟩
        exact ⟨by omega, rfl, rfl, rfl, hne⟩
      | alignMismatch fname i hal aal =>
        rcases hprop with ⟨hi, rfl, rfl, rfl, hne⟩
        exact ⟨by omega, rfl, rfl, rfl, hne⟩
      | strideSkew _ _ _ => exact hprop.elim

/-- Soundness of `checkStructAbi`: every reported mismatch witnesses a live field offset/size/align
discrepancy or a stride skew on a live struct without dead trailing fields. -/
theorem checkStructAbi_sound (hs : HostStruct) (air : AirStructLayout) (m : AbiMismatch)
    (hm : m ∈ checkStructAbi hs air) : AbiMismatchHolds hs air m := by
  unfold checkStructAbi at hm
  simp only [List.mem_append] at hm
  rcases hm with hmFields | hmStride
  · obtain ⟨k, hf, af, hh, ha, hlive, hprop⟩ := checkFieldsAbi_sound 0 hs.fields air.fields m hmFields
    cases m with
    | fieldOffsetDrift fname i ho ao =>
      rcases hprop with ⟨hi, rfl, rfl, rfl, hne⟩
      have hi' : i = k := by omega
      subst hi'
      exact ⟨hf, af, hh, ha, hlive, rfl, rfl, rfl, hne⟩
    | sizeMismatch fname i hsz asz =>
      rcases hprop with ⟨hi, rfl, rfl, rfl, hne⟩
      have hi' : i = k := by omega
      subst hi'
      exact ⟨hf, af, hh, ha, hlive, rfl, rfl, rfl, hne⟩
    | alignMismatch fname i hal aal =>
      rcases hprop with ⟨hi, rfl, rfl, rfl, hne⟩
      have hi' : i = k := by omega
      subst hi'
      exact ⟨hf, af, hh, ha, hlive, rfl, rfl, rfl, hne⟩
    | strideSkew _ _ _ => exact hprop.elim
  · split at hmStride
    · rename_i hcond
      simp only [List.mem_singleton] at hmStride
      subst hmStride
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true, bne_iff_ne] at hcond
      rcases hcond with ⟨⟨⟨hf, hmem, hlive⟩, hnotDead⟩, hne⟩
      exact ⟨rfl, rfl, rfl, hne, hnotDead, hf, hmem, hlive⟩
    · simp at hmStride

/-- Batch soundness of `checkStructAbiAll`. -/
theorem checkStructAbiAll_sound (pairs : List (HostStruct × AirStructLayout))
    (name : String) (m : AbiMismatch)
    (hm : (name, m) ∈ checkStructAbiAll pairs) :
    ∃ hs air, (hs, air) ∈ pairs ∧ hs.name = name ∧ AbiMismatchHolds hs air m := by
  unfold checkStructAbiAll at hm
  rw [List.mem_flatMap] at hm
  obtain ⟨⟨hs, air⟩, hpair, hmap⟩ := hm
  rw [List.mem_map] at hmap
  obtain ⟨m', hm', heq⟩ := hmap
  injection heq with hname hmEq
  subst hname hmEq
  exact ⟨hs, air, hpair, rfl, checkStructAbi_sound hs air m' hm'⟩

private theorem checkFieldsAbi_self (idx : Nat) (hfs : List HostField) :
    checkFieldsAbi idx hfs
      (hfs.zipIdx.map fun (hf, i) =>
        { index := i + idx, offset := hf.offset, size := hf.size, align := hf.align, alloc := hf.size }) = [] := by
  induction hfs generalizing idx with
  | nil => simp [checkFieldsAbi]
  | cons hf rest ih =>
    simp only [List.zipIdx_cons, List.map_cons, checkFieldsAbi]
    have hhead : checkFieldAbi idx hf
        { index := 0 + idx, offset := hf.offset, size := hf.size, align := hf.align, alloc := hf.size } = [] := by
      unfold checkFieldAbi
      cases hf.isDead <;> simp
    rw [hhead, List.nil_append]
    have htail :
        (rest.zipIdx 1).map (fun p =>
          { index := p.2 + idx, offset := p.1.offset, size := p.1.size, align := p.1.align, alloc := p.1.size : AirFieldLayout }) =
        rest.zipIdx.map (fun p =>
          { index := p.2 + (idx + 1), offset := p.1.offset, size := p.1.size, align := p.1.align, alloc := p.1.size : AirFieldLayout }) := by
      rw [List.zipIdx_succ, List.map_map]
      apply List.map_congr_left
      intro p _
      simp only [Function.comp_apply]
      congr 1
      omega
    rw [htail]
    exact ih (idx + 1)

/-- Reflexivity: comparing a host struct against its identical AIR projection yields zero mismatches. -/
theorem checkStructAbi_reflexive (hs : HostStruct) :
    checkStructAbi hs (airLayoutOfHost hs) = [] := by
  unfold checkStructAbi airLayoutOfHost
  have hf := checkFieldsAbi_self 0 hs.fields
  simp only [Nat.add_zero] at hf
  simp [hf]

/-- Zero-FP dead-field theorem: a dead field never produces a field mismatch. -/
theorem dead_field_never_mismatches (idx : Nat) (hf : HostField) (af : AirFieldLayout)
    (hdead : hf.isDead = true) : checkFieldAbi idx hf af = [] := by
  simp [checkFieldAbi, hdead]

/-- Zero-FP dead-trailing-field theorem: appending a dead trailing field to a struct suppresses
stride-skew reporting regardless of trailing host padding. -/
theorem dead_trailing_no_stride_skew (hs : HostStruct) (air : AirStructLayout)
    (htrail : hasDeadTrailing hs.fields = true) :
    ∀ sname hst ast, AbiMismatch.strideSkew sname hst ast ∉ checkStructAbi hs air := by
  intro sname hst ast hmem
  have hholds := checkStructAbi_sound hs air (.strideSkew sname hst ast) hmem
  rcases hholds with ⟨_, _, _, _, hnotDead, _⟩
  rw [htrail] at hnotDead
  cases hnotDead

end AIRLean.Verdict.AbiLayout
