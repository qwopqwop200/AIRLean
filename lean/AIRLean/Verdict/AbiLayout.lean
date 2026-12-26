import AIRLean.Sem.Layout

/-! # Host-vs-AIR Struct ABI Equivalence Verifier (`AIRLean.Verdict.AbiLayout`) -/

namespace AIRLean.Verdict.AbiLayout
open AIRLean.IR AIRLean.Sem

structure HostField where
  name : String
  offset : Nat
  size : Nat
  align : Nat
  isDead : Bool := false
  deriving Repr, DecidableEq, Inhabited

structure HostStruct where
  name : String
  fields : List HostField
  size : Nat
  align : Nat
  stride : Nat := size
  deriving Repr, DecidableEq, Inhabited

structure AirFieldLayout where
  index : Nat
  offset : Nat
  size : Nat
  align : Nat
  alloc : Nat
  deriving Repr, DecidableEq, Inhabited

structure AirStructLayout where
  name : String
  fields : List AirFieldLayout
  size : Nat
  align : Nat
  alloc : Nat
  packed : Bool := false
  deriving Repr, DecidableEq, Inhabited

inductive AbiMismatch where
  | fieldOffsetDrift (fieldName : String) (fieldIndex : Nat) (hostOffset : Nat) (airOffset : Nat)
  | strideSkew (structName : String) (hostStride : Nat) (airStride : Nat)
  | sizeMismatch (fieldName : String) (fieldIndex : Nat) (hostSize : Nat) (airSize : Nat)
  | alignMismatch (fieldName : String) (fieldIndex : Nat) (hostAlign : Nat) (airAlign : Nat)
  deriving Repr, DecidableEq, Inhabited

def zipAirFields (idx : Nat) : List Info → List Nat → List AirFieldLayout
  | [], _ | _, [] => []
  | info :: is, off :: os =>
    { index := idx, offset := off, size := info.size, align := info.align, alloc := info.alloc } ::
      zipAirFields (idx + 1) is os

def airStructFromLayout (L : Layout) (name : String) (fieldTys : List Ty) (packed : Bool := false) :
    R AirStructLayout :=
  match fieldTys.mapM L.info with
  | .error e => .error e
  | .ok infos =>
    let (stInfo, offs) := structLayout packed infos
    .ok { name, fields := zipAirFields 0 infos offs, size := stInfo.size,
          align := stInfo.align, alloc := stInfo.alloc, packed }

def hasDeadTrailing (fs : List HostField) : Bool :=
  match fs.reverse with | f :: _ => f.isDead | [] => false

def checkFieldAbi (idx : Nat) (hf : HostField) (af : AirFieldLayout) : List AbiMismatch :=
  if hf.isDead then []
  else
    (if hf.offset != af.offset then [.fieldOffsetDrift hf.name idx hf.offset af.offset] else []) ++
    (if hf.size != af.size then [.sizeMismatch hf.name idx hf.size af.size] else []) ++
    (if hf.align != af.align then [.alignMismatch hf.name idx hf.align af.align] else [])

def checkFieldsAbi (idx : Nat) : List HostField → List AirFieldLayout → List AbiMismatch
  | [], _ | _, [] => []
  | hf :: hfs, af :: afs => checkFieldAbi idx hf af ++ checkFieldsAbi (idx + 1) hfs afs

/-- Decidable host-vs-AIR struct ABI checker (dead fields skipped; dead trailing suppresses stride skew). -/
def checkStructAbi (hs : HostStruct) (air : AirStructLayout) : List AbiMismatch :=
  checkFieldsAbi 0 hs.fields air.fields ++
  if hs.fields.any (!·.isDead) && !hasDeadTrailing hs.fields && hs.stride != air.alloc then
    [.strideSkew hs.name hs.stride air.alloc]
  else []

def checkStructAbiAll (pairs : List (HostStruct × AirStructLayout)) : List (String × AbiMismatch) :=
  pairs.flatMap fun (hs, air) => (checkStructAbi hs air).map (hs.name, ·)

def airLayoutOfHost (hs : HostStruct) : AirStructLayout :=
  { name := hs.name,
    fields := hs.fields.zipIdx.map fun (hf, i) =>
      { index := i, offset := hf.offset, size := hf.size, align := hf.align, alloc := hf.size },
    size := hs.size, align := hs.align, alloc := hs.stride, packed := false }

/-! ## Soundness & Layout Proofs -/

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
      infos.length = offs.length → (hk : k < infos.length) →
      ∃ off, offs[k]? = some off ∧
        (zipAirFields idx infos offs)[k]? =
          some { index := idx + k, offset := off, size := infos[k].size,
                 align := infos[k].align, alloc := infos[k].alloc }
  | [], _, _, _, hk => by simp at hk
  | _ :: _, [], _, hlen, _ => by simp at hlen
  | _ :: _, off :: _, 0, _, _ => ⟨off, rfl, by simp [zipAirFields]⟩
  | _ :: is, _ :: os, k + 1, hlen, hk => by
    obtain ⟨off', hoff', hzip⟩ := zipAirFields_getElem? (idx + 1) is os k (by simpa using hlen) (by simpa using hk)
    exact ⟨off', hoff', by simpa [zipAirFields, show idx + 1 + k = idx + (k + 1) by omega] using hzip⟩

private theorem zipAirFields_length (idx : Nat) :
    ∀ (infos : List Info) (offs : List Nat),
      infos.length = offs.length → (zipAirFields idx infos offs).length = infos.length
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by simp at h
  | _ :: is, _ :: os, h => by simp [zipAirFields, zipAirFields_length (idx + 1) is os (by simpa using h)]

theorem airStructFromLayout_fields_fit (L : Layout) (name : String) (tys : List Ty) (packed : Bool)
    (air : AirStructLayout) (h : airStructFromLayout L name tys packed = .ok air) :
    ∀ i (hi : i < air.fields.length),
      air.fields[i].offset + air.fields[i].alloc ≤ air.size := by
  unfold airStructFromLayout at h
  cases hm : tys.mapM L.info with
  | error e => simp [hm] at h
  | ok infos =>
    simp only [hm, Except.ok.injEq] at h; subst h
    have hlen : infos.length = (structLayout packed infos).2.length := (structGo_spec packed infos 0 1).2.2.1.symm
    have hzlen := zipAirFields_length 0 infos (structLayout packed infos).2 hlen
    intro i hi
    have hi' : i < infos.length := by simpa [hzlen] using hi
    obtain ⟨off1, hoff1, hfit⟩ := struct_field_fits packed infos i hi'
    obtain ⟨off2, hoff2, hzip⟩ := zipAirFields_getElem? 0 infos (structLayout packed infos).2 i hlen hi'
    cases Option.some.inj (hoff1.symm.trans hoff2)
    simpa [Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans hzip)] using hfit

private def fieldMismatchProp (idx : Nat) (hf : HostField) (af : AirFieldLayout) : AbiMismatch → Prop
  | .fieldOffsetDrift fname i ho ao => i = idx ∧ fname = hf.name ∧ ho = hf.offset ∧ ao = af.offset ∧ ho ≠ ao
  | .sizeMismatch fname i hsz asz => i = idx ∧ fname = hf.name ∧ hsz = hf.size ∧ asz = af.size ∧ hsz ≠ asz
  | .alignMismatch fname i hal aal => i = idx ∧ fname = hf.name ∧ hal = hf.align ∧ aal = af.align ∧ hal ≠ aal
  | .strideSkew .. => False

private theorem checkFieldAbi_sound (idx : Nat) (hf : HostField) (af : AirFieldLayout)
    (m : AbiMismatch) (hm : m ∈ checkFieldAbi idx hf af) :
    hf.isDead = false ∧ fieldMismatchProp idx hf af m := by
  unfold checkFieldAbi at hm
  cases hd : hf.isDead <;> simp only [hd, Bool.false_eq_true, ↓reduceIte, List.mem_append] at hm
  · refine ⟨rfl, ?_⟩
    rcases hm with (h | h) | h <;> (split at h <;> simp_all [fieldMismatchProp])
  · simp at hm

private theorem checkFieldsAbi_sound :
    ∀ (idx : Nat) (hfs : List HostField) (afs : List AirFieldLayout) (m : AbiMismatch),
      m ∈ checkFieldsAbi idx hfs afs →
      ∃ k hf af, hfs[k]? = some hf ∧ afs[k]? = some af ∧ hf.isDead = false ∧
        fieldMismatchProp (idx + k) hf af m
  | _, [], _, _, hm | _, _ :: _, [], _, hm => by simp [checkFieldsAbi] at hm
  | idx, hf :: hfs, af :: afs, m, hm => by
    simp only [checkFieldsAbi, List.mem_append] at hm
    rcases hm with hmHead | hmTail
    · obtain ⟨hlive, hprop⟩ := checkFieldAbi_sound idx hf af m hmHead
      exact ⟨0, hf, af, rfl, rfl, hlive, by simpa using hprop⟩
    · obtain ⟨k, hf', af', hh, ha, hlive, hprop⟩ := checkFieldsAbi_sound (idx + 1) hfs afs m hmTail
      exact ⟨k + 1, hf', af', by simpa using hh, by simpa using ha, hlive,
        by simpa [show idx + 1 + k = idx + (k + 1) by omega] using hprop⟩

theorem checkStructAbi_sound (hs : HostStruct) (air : AirStructLayout) (m : AbiMismatch)
    (hm : m ∈ checkStructAbi hs air) : AbiMismatchHolds hs air m := by
  simp only [checkStructAbi, List.mem_append] at hm
  rcases hm with hmFields | hmStride
  · obtain ⟨k, hf, af, hh, ha, hlive, hprop⟩ := checkFieldsAbi_sound 0 hs.fields air.fields m hmFields
    cases m <;> (try exact hprop.elim)
    all_goals
      rcases hprop with ⟨rfl, rfl, rfl, rfl, hne⟩
      exact ⟨hf, af, by simpa using hh, by simpa using ha, hlive, rfl, rfl, rfl, hne⟩
  · split at hmStride
    · rename_i hcond; simp only [List.mem_singleton] at hmStride; subst hmStride
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true, bne_iff_ne] at hcond
      rcases hcond with ⟨⟨⟨hf, hmem, hlive⟩, hnotDead⟩, hne⟩
      exact ⟨rfl, rfl, rfl, hne, hnotDead, hf, hmem, hlive⟩
    · simp at hmStride

theorem checkStructAbiAll_sound (pairs : List (HostStruct × AirStructLayout))
    (name : String) (m : AbiMismatch) (hm : (name, m) ∈ checkStructAbiAll pairs) :
    ∃ hs air, (hs, air) ∈ pairs ∧ hs.name = name ∧ AbiMismatchHolds hs air m := by
  simp only [checkStructAbiAll, List.mem_flatMap, List.mem_map, Prod.mk.injEq] at hm
  obtain ⟨⟨hs, air⟩, hpair, m', hm', rfl, rfl⟩ := hm
  exact ⟨hs, air, hpair, rfl, checkStructAbi_sound hs air m' hm'⟩

private theorem checkFieldsAbi_self (idx j : Nat) (hfs : List HostField) :
    checkFieldsAbi idx hfs
      ((hfs.zipIdx j).map fun (hf, i) =>
        { index := i, offset := hf.offset, size := hf.size, align := hf.align, alloc := hf.size }) = [] := by
  induction hfs generalizing idx j with
  | nil => rfl
  | cons hf rest ih =>
    simp only [List.zipIdx_cons, List.map_cons, checkFieldsAbi, ih (idx + 1) (j + 1), List.append_nil]
    cases hf.isDead <;> simp [checkFieldAbi]

theorem checkStructAbi_reflexive (hs : HostStruct) :
    checkStructAbi hs (airLayoutOfHost hs) = [] := by
  simp [checkStructAbi, airLayoutOfHost, checkFieldsAbi_self 0 0 hs.fields]

theorem dead_field_never_mismatches (idx : Nat) (hf : HostField) (af : AirFieldLayout)
    (hdead : hf.isDead = true) : checkFieldAbi idx hf af = [] := by simp [checkFieldAbi, hdead]

theorem dead_trailing_no_stride_skew (hs : HostStruct) (air : AirStructLayout)
    (htrail : hasDeadTrailing hs.fields = true) :
    ∀ sname hst ast, AbiMismatch.strideSkew sname hst ast ∉ checkStructAbi hs air := fun sname hst ast hmem => by
  have ⟨_, _, _, _, hnotDead, _⟩ := checkStructAbi_sound hs air (.strideSkew sname hst ast) hmem
  simp [htrail] at hnotDead

end AIRLean.Verdict.AbiLayout
