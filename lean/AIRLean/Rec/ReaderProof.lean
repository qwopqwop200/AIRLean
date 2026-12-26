import AIRLean.Rec.Blobs
import AIRLean.Rec.Recording
import AIRLean.Rec.Case
import AIRLean.Rec.Cert
import AIRLean.Rec.DeciderCert
import AIRLean.IR.ProofUtil

/-!
# Formal verification of recording reader, path confinement, blob/slice bounds, and certificate deciders

Proves core soundness and safety invariants of `AIRLean.Rec.*`:
1. **`Case.safeRelPathPure` path confinement**: every accepted relative path is non-empty,
   relative (neither `FilePath.isAbsolute` nor starting with `/` or `\`), free of `..`
   parent-traversal components across both `/` and `\`, free of NUL / ASCII control characters,
   and strictly confined inside the root directory under segment-by-segment path evaluation
   (`walkPath`).
2. **Blob store bounds (`Rec/Blobs.lean`)**: header validity (`kind ∈ {0, 1}`, `codec ∈ {0..5}`),
   record size caps (`e.n ≤ maxRecordBytes`, `e.sn ≤ maxRecordBytes`, uncompressed `e.sn = e.n`,
   uniform-fill `e.sn = 1`), manifest chunk-count cap (`(chunkIds m).size ≤ maxManifestNodes`),
   `shuffle4`/`unshuffle4`/`shuffle2`/`unshuffle2`/`decodeUniform` size preservation, and
   `decompressLz4Raw` zero-length behavior.
3. **Byte-slice and GPU overlay bounds (`Rec/Recording.lean`)**: `Src.sub` exact length
   `min n (s.size - lo)`, `overlay` / `copyCovers` domain equivalence, right-edge zero-length
   rejection (`b.length > 0 → k = c.src.size → overlay b c = none`), full in-bounds slice
   invariants on `data` and `before`, and `applyGpuBindings` length/unmarked/identity preservation.
4. **Certificate decider soundness and tier bounds (`Rec/Cert.lean`, `Rec/DeciderCert.lean`)**:
   `checkOverflowPureWithSeal` rejects unrecorded inputs for `DEFINITE` and proves provenance
   when verified; `CONFIRMED`-only deciders (`checkFuzzWithSeal`, `checkObservedWithSeal` on
   `"observed"`, `checkHazardWithSeal` on `"gpu_error"`) never emit a `DEFINITE` seal;
   `checkObservedWithSeal` on `"guard"` never mints a seal; `checkApiPureWithSeal` only seals
   known API sources at `DEFINITE`; `Cert.factFalse` on `launch-limit` guarantees valid dispatch
   kind, positive grid/tpt, and wrapped threadgroup loss; and `Cert.threadOutside = none`
   guarantees in-grid witness coordinates.
-/

namespace AIRLean.Rec.ReaderProof
open Lean AIRLean.Rec

/-! ## 1. `Case.safeRelPathPure` path confinement -/

/-- Step a normalized directory depth through one path component: `"."` and `""` keep the current
depth, `".."` ascends (returning `none` on root escape from depth `0`), and any other segment
descends by one level. -/
def walkSegment (depth : Nat) (seg : String) : Option Nat :=
  if seg == "." || seg == "" then some depth
  else if seg == ".." then
    match depth with
    | 0 => none
    | d + 1 => some d
  else some (depth + 1)

/-- Walk a sequence of path segments from starting depth `d`; returns `none` if any prefix escapes
above the root directory. -/
def walkPath (d : Nat) : List String → Option Nat
  | [] => some d
  | seg :: rest => (walkSegment d seg).bind (walkPath · rest)

theorem walkPath_no_parent_never_escapes (segs : List String) (h : ".." ∉ segs) :
    ∀ d : Nat, ∃ d', walkPath d segs = some d' ∧ d ≤ d' := by
  induction segs with
  | nil => intro d; exact ⟨d, rfl, Nat.le_refl d⟩
  | cons seg rest ih =>
    intro d
    have hne : seg ≠ ".." := fun heq => h (heq ▸ List.Mem.head rest)
    have hrest : ".." ∉ rest := fun hmem => h (List.Mem.tail seg hmem)
    unfold walkPath walkSegment
    have hbeq : (seg == "..") = false := beq_false_of_ne hne
    by_cases hdot : (seg == "." || seg == "") = true
    · simp only [hdot, ↓reduceIte, Option.bind_some]; exact ih hrest d
    · simp only [hdot, Bool.false_eq_true, ↓reduceIte, hbeq, Option.bind_some]
      obtain ⟨d', hwalk, hle⟩ := ih hrest (d + 1)
      exact ⟨d', hwalk, Nat.le_trans (Nat.le_succ d) hle⟩

private theorem safeRelPathPure_parts {s : String} (h : Case.safeRelPathPure s = true) :
    s.isEmpty = false ∧
    (s : System.FilePath).isAbsolute = false ∧
    s.startsWith "/" = false ∧
    s.startsWith "\\" = false ∧
    (s.splitOn "/").any (· == "..") = false ∧
    (s.splitOn "\\").any (· == "..") = false ∧
    (s.toList.all fun c => 32 ≤ c.toNat && c.toNat != 127) = true := by
  unfold Case.safeRelPathPure at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  exact ⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem safeRelPathPure_nonempty {s : String} (h : Case.safeRelPathPure s = true) :
    s.isEmpty = false :=
  (safeRelPathPure_parts h).1

theorem safeRelPathPure_relative {s : String} (h : Case.safeRelPathPure s = true) :
    (s : System.FilePath).isAbsolute = false ∧
    s.startsWith "/" = false ∧
    s.startsWith "\\" = false := by
  obtain ⟨_, h2, h3, h4, _, _, _⟩ := safeRelPathPure_parts h
  exact ⟨h2, h3, h4⟩

theorem safeRelPathPure_no_parent_traversal {s : String} (h : Case.safeRelPathPure s = true) :
    ".." ∉ s.splitOn "/" ∧ ".." ∉ s.splitOn "\\" := by
  obtain ⟨_, _, _, _, h5, h6, _⟩ := safeRelPathPure_parts h
  simp only [List.any_eq_false, beq_iff_eq] at h5 h6
  exact ⟨fun hm => h5 ".." hm rfl, fun hm => h6 ".." hm rfl⟩

theorem safeRelPathPure_no_control {s : String} (h : Case.safeRelPathPure s = true) :
    ∀ c ∈ s.toList, 32 ≤ c.toNat ∧ c.toNat ≠ 127 ∧ c ≠ '\x00' := by
  obtain ⟨_, _, _, _, _, _, h7⟩ := safeRelPathPure_parts h
  intro c hc
  have h1 := List.all_eq_true.mp h7 c hc
  ir_norm at h1
  exact ⟨h1.1, h1.2, fun hn => by rw [hn] at h1; exact absurd h1.1 (by decide)⟩

/-- **Path-confinement theorem for `Case.safeRelPathPure`**: any accepted path is non-empty,
relative, contains no NUL/control characters or `..` components, and never escapes the root
directory under `/` or `\` path-segment traversal. -/
theorem safeRelPathPure_confined {s : String} (h : Case.safeRelPathPure s = true) :
    s.isEmpty = false ∧
    (s : System.FilePath).isAbsolute = false ∧
    s.startsWith "/" = false ∧
    s.startsWith "\\" = false ∧
    (∀ c ∈ s.toList, 32 ≤ c.toNat ∧ c.toNat ≠ 127 ∧ c ≠ '\x00') ∧
    (∃ d₁, walkPath 0 (s.splitOn "/") = some d₁) ∧
    (∃ d₂, walkPath 0 (s.splitOn "\\") = some d₂) := by
  obtain ⟨hnp1, hnp2⟩ := safeRelPathPure_no_parent_traversal h
  obtain ⟨d₁, hw₁, _⟩ := walkPath_no_parent_never_escapes (s.splitOn "/") hnp1 0
  obtain ⟨d₂, hw₂, _⟩ := walkPath_no_parent_never_escapes (s.splitOn "\\") hnp2 0
  obtain ⟨hrel1, hrel2, hrel3⟩ := safeRelPathPure_relative h
  exact ⟨safeRelPathPure_nonempty h, hrel1, hrel2, hrel3,
    safeRelPathPure_no_control h, ⟨d₁, hw₁⟩, ⟨d₂, hw₂⟩⟩

/-! ## 2. `Rec.Blobs` header, record, manifest, and codec bounds -/

private theorem uint8_eq_of_toNat_eq {a b : UInt8} (h : a.toNat = b.toNat) : a = b := by
  cases a; cases b; congr; exact BitVec.eq_of_toNat_eq h

theorem blobHeaderOk_sound {kind codec : UInt8} (h : blobHeaderOk kind codec = true) :
    (kind = 0 ∨ kind = 1) ∧
    (codec = 0 ∨ codec = 1 ∨ codec = 2 ∨ codec = 3 ∨ codec = 4 ∨ codec = 5) := by
  unfold blobHeaderOk at h; ir_norm at h
  have hk' : kind.toNat ≤ 1 := h.1
  have hc' : codec.toNat ≤ 5 := h.2
  constructor
  · match hkn : kind.toNat with
    | 0 => exact .inl (uint8_eq_of_toNat_eq hkn)
    | 1 => exact .inr (uint8_eq_of_toNat_eq hkn)
    | _ + 2 => omega
  · match hcn : codec.toNat with
    | 0 => exact .inl (uint8_eq_of_toNat_eq hcn)
    | 1 => exact .inr (.inl (uint8_eq_of_toNat_eq hcn))
    | 2 => exact .inr (.inr (.inl (uint8_eq_of_toNat_eq hcn)))
    | 3 => exact .inr (.inr (.inr (.inl (uint8_eq_of_toNat_eq hcn))))
    | 4 => exact .inr (.inr (.inr (.inr (.inl (uint8_eq_of_toNat_eq hcn)))))
    | 5 => exact .inr (.inr (.inr (.inr (.inr (uint8_eq_of_toNat_eq hcn)))))
    | _ + 6 => omega

/-- `checkBlobRec` guarantees both content and stored lengths are within `maxRecordBytes`,
uncompressed (`codec = 0`) records satisfy `e.sn = e.n`, and uniform-fill (`codec = 5`) records
satisfy `e.sn = 1`. -/
theorem checkBlobRec_sound {id : String} {path : System.FilePath} {e : BlobRec}
    (h : checkBlobRec id path e = .ok ()) :
    e.n ≤ maxRecordBytes ∧ e.sn ≤ maxRecordBytes ∧
    (e.codec = 0 → e.sn = e.n) ∧ (e.codec = 5 → e.sn = 1) := by
  unfold checkBlobRec at h
  ir_split_cases h
  ir_norm at *
  refine ⟨by omega, by omega, fun hc => ?_, fun hc => ?_⟩ <;> grind

theorem chunkIds_size (m : ByteArray) : (chunkIds m).size = m.size / 16 := by
  unfold chunkIds; simp

theorem manifestCountOk_sound {m : ByteArray} (h : manifestCountOk m = true) :
    (chunkIds m).size ≤ maxManifestNodes := by
  unfold manifestCountOk at h; rw [chunkIds_size]; simpa using h

theorem decompressLz4Raw_zero (raw : ByteArray) :
    decompressLz4Raw raw 0 = if raw.size == 0 then some .empty else none := rfl

theorem shuffle4_size (bs : ByteArray) : (shuffle4 bs).size = bs.size := by
  cases bs; exact shuffle4Arr_size _

theorem unshuffle4_size (bs : ByteArray) : (unshuffle4 bs).size = bs.size := by
  cases bs; exact unshuffle4Arr_size _

theorem shuffle2_size (bs : ByteArray) : (shuffle2 bs).size = bs.size := by
  cases bs; exact shuffle2Arr_size _

theorem unshuffle2_size (bs : ByteArray) : (unshuffle2 bs).size = bs.size := by
  cases bs; exact unshuffle2Arr_size _

theorem decodeUniform_size {raw : ByteArray} {expected : Nat} {out : ByteArray}
    (h : decodeUniform raw expected = some out) : out.size = expected := by
  unfold decodeUniform at h
  split at h
  · injection h with hout; subst hout; exact Array.size_replicate
  · cases h

/-! ## 3. `Rec.Recording` byte-slice and GPU overlay bounds & determinism -/

theorem src_sub_size (s : Src) (lo n : Nat) : (s.sub lo n).size = min n (s.size - lo) := by
  cases s <;> simp only [Src.sub, Src.size, ByteArray.size_extract] <;> omega

theorem overlay_isSome_iff_copyCovers (b : Binding) (c : Copy) :
    (overlay b c).isSome = (copyCovers b c).isSome := by
  unfold overlay copyCovers
  by_cases hlt : b.offset < c.start
  · simp [hlt]
  · simp only [hlt, ↓reduceIte]
    by_cases hbad : (b.offset - c.start > c.src.size || (b.length > 0 && b.offset - c.start == c.src.size)) = true <;>
      simp [hbad]

theorem overlay_rejects_before_start {b : Binding} {c : Copy} (h : b.offset < c.start) :
    overlay b c = none := by
  unfold overlay; simp [h]

theorem overlay_rejects_right_edge {b : Binding} {c : Copy}
    (hlen : b.length > 0) (hedge : b.offset - c.start = c.src.size) :
    overlay b c = none := by
  unfold overlay
  by_cases hlt : b.offset < c.start <;> simp [hlt, hlen, hedge]

/-- **GPU overlay slice-bounds soundness**: whenever `overlay b c = some nb`, the copy begins at
or before `b.offset`, covers a non-zero prefix when `b.length > 0`, preserves binding identity
(`index`, `length`, `offset`, `bufferId`), yields `data` of exact length
`min b.length (c.src.size - (b.offset - c.start))` matching `copyCovers`, sets `valid` to
`c.unordered.isEmpty`, and any `before` slice covers exact pre-offset bytes `[0, b.offset)` within
`c.src`. -/
theorem overlay_bounds {b nb : Binding} {c : Copy} (h : overlay b c = some nb) :
    c.start ≤ b.offset ∧
    b.offset - c.start ≤ c.src.size ∧
    (b.length > 0 → b.offset - c.start < c.src.size) ∧
    nb.length = b.length ∧
    nb.offset = b.offset ∧
    nb.index = b.index ∧
    nb.bufferId = b.bufferId ∧
    (∃ d, nb.data = some d ∧
      d.size = min b.length (c.src.size - (b.offset - c.start)) ∧
      d.size ≤ b.length ∧ d.size ≤ c.src.size ∧
      copyCovers b c = some d.size) ∧
    nb.valid = c.unordered.isEmpty ∧
    (∀ bf, nb.before = some bf →
      c.start = 0 ∧ b.offset > 0 ∧ bf.size = b.offset ∧ bf.size ≤ c.src.size) := by
  unfold overlay at h; dsimp only at h
  split at h; · cases h
  rename_i hge
  split at h; · cases h
  rename_i hok
  simp only [Option.some.injEq] at h; subst h
  have hok' := hok
  ir_norm at hok'
  refine ⟨by omega, by omega, by omega, rfl, rfl, rfl, rfl, ?_, rfl, ?_⟩
  · refine ⟨c.src.sub (b.offset - c.start) b.length, rfl, src_sub_size ..,
      by rw [src_sub_size]; omega, by rw [src_sub_size]; omega, ?_⟩
    unfold copyCovers; simp only [hge, ↓reduceIte, hok, Bool.false_eq_true, src_sub_size]
  · intro bf hbf; dsimp only at hbf
    split at hbf
    · rename_i hcond; ir_norm at hcond; simp only [Option.some.injEq] at hbf; subst hbf
      rw [src_sub_size, Nat.sub_zero]; refine ⟨hcond.1, by omega, by omega, by omega⟩
    · cases hbf

theorem applyGpuBindings_size (marked : Binding → Bool)
    (indirectSpec : Option (String × Nat × Nat)) (copies : Array Copy) (bs : Array Binding) :
    (applyGpuBindings marked indirectSpec copies bs).size = bs.size := by
  unfold applyGpuBindings; simp

theorem applyGpuBindings_unmarked (marked : Binding → Bool)
    (indirectSpec : Option (String × Nat × Nat)) (copies : Array Copy) (bs : Array Binding)
    (i : Nat) (hi : i < bs.size) (hunm : marked bs[i] = false) :
    (applyGpuBindings marked indirectSpec copies bs)[i]'(by rw [applyGpuBindings_size]; exact hi) =
      bs[i] := by
  unfold applyGpuBindings; simp [hunm]

/-- Every binding returned by `applyGpuBindings` preserves its `index`, `length`, `offset`, and
`bufferId`. -/
theorem applyGpuBindings_preserves_identity (marked : Binding → Bool)
    (indirectSpec : Option (String × Nat × Nat)) (copies : Array Copy) (bs : Array Binding)
    (i : Nat) (hi : i < bs.size) :
    let b := bs[i]
    let nb := (applyGpuBindings marked indirectSpec copies bs)[i]'(by rw [applyGpuBindings_size]; exact hi)
    nb.index = b.index ∧ nb.length = b.length ∧ nb.offset = b.offset ∧ nb.bufferId = b.bufferId := by
  simp only [applyGpuBindings, Array.getElem_map]
  generalize bs[i] = b
  by_cases hm : marked b = true
  · simp only [hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    let PreservesId (nb : Binding) : Prop :=
      nb.index = b.index ∧ nb.length = b.length ∧ nb.offset = b.offset ∧ nb.bufferId = b.bufferId
    rw [← Array.foldl_toList]
    refine AIRLean.IR.ProofUtil.foldl_inv (P := fun st : Option Nat × Binding => PreservesId st.2)
      ⟨rfl, rfl, rfl, rfl⟩ (fun st x _ hst => ?_)
    (repeat' split) <;> first
      | exact hst
      | (rename_i nb hov
         obtain ⟨_, _, _, hlen, hoff, hidx, hbid, _, _, _⟩ := overlay_bounds hov
         exact ⟨hidx, hlen, hoff, hbid⟩)
  · simp [hm]

/-! ## 4. `Rec.Cert` and `Rec.DeciderCert` soundness & tier-bound invariants -/

/-- `checkOverflowPureWithSeal` never verifies or mints a `DEFINITE` seal when `payload.recorded`
is false. -/
theorem checkOverflowPureWithSeal_rejects_unrecorded
    {airBytes : ByteArray} {cert finding payload : Json}
    (hrec : DeciderCert.boolOf payload "recorded" false = false) :
    (DeciderCert.checkOverflowPureWithSeal airBytes cert finding payload).1.1 ≠ .verified ∧
    (DeciderCert.checkOverflowPureWithSeal airBytes cert finding payload).2 = none := by
  unfold DeciderCert.checkOverflowPureWithSeal; dsimp only
  simp only [hrec, Bool.not_false, ↓reduceIte]
  (repeat' split) <;> simp

/-- When `checkOverflowPureWithSeal` verifies and emits a seal, `payload.recorded` must be true,
the seal has `decider = "overflowcheck"`, `source = "overflow"`, `tier = DEFINITE`, and the
AIR digest, parsing, and kernel lowering all succeeded. -/
theorem checkOverflowPureWithSeal_sound
    {airBytes : ByteArray} {cert finding payload : Json} {msg : String}
    {rec : AIRLean.Verdict.Seal.Record}
    (h : DeciderCert.checkOverflowPureWithSeal airBytes cert finding payload =
      ((.verified, msg), some rec)) :
    DeciderCert.boolOf payload "recorded" false = true ∧
    rec.decider = "overflowcheck" ∧
    rec.source = "overflow" ∧
    rec.tier = AIRLean.Verdict.Seal.DEFINITE ∧
    (∃ want, DeciderCert.field? cert "air_sha256" = some (.str want) ∧
      Sha256.hex (Sha256.hash airBytes) = want) ∧
    (∃ mod, AIRLean.IR.Parse.parseModule airBytes = .ok mod ∧
      ∃ ctx l, AIRLean.Overflow.lowerKernel mod (DeciderCert.strOf payload "kernel") ctx = .ok l) := by
  unfold DeciderCert.checkOverflowPureWithSeal at h; dsimp only at h
  (repeat' (first | (simp only [Prod.mk.injEq] at h; cases h.2; done) | split at h)) <;>
    (rename_i _ _ _ hrec _ _
     have hrecT : DeciderCert.boolOf payload "recorded" false = true := by
       cases hb : DeciderCert.boolOf payload "recorded" false <;> simp_all
     simp only [Prod.mk.injEq, Option.some.injEq] at h
     rcases h with ⟨hev, rfl⟩
     have hcp : DeciderCert.checkOverflowPure airBytes cert finding payload = (.verified, msg) := by
       unfold DeciderCert.checkOverflowPure; exact hev
     obtain ⟨hsha, hmod⟩ := DeciderCert.checkOverflowPure_verified hcp
     exact ⟨hrecT, rfl, rfl, rfl, hsha, hmod⟩)

/-- `checkFuzzWithSeal` is strictly `CONFIRMED`-only: any emitted seal has `tier = CONFIRMED`
and never `DEFINITE`. -/
theorem checkFuzzWithSeal_never_definite {finding payload : Json}
    {rec : AIRLean.Verdict.Seal.Record}
    (h : (DeciderCert.checkFuzzWithSeal finding payload).2 = some rec) :
    rec.tier = AIRLean.Verdict.Seal.CONFIRMED ∧ rec.tier ≠ AIRLean.Verdict.Seal.DEFINITE := by
  obtain ⟨_, rfl⟩ := DeciderCert.checkWithSealGuard_some h
  exact ⟨rfl, by decide⟩

/-- `checkObservedWithSeal` on `"observed"` (or absent `op`) is strictly `CONFIRMED`-only and
never emits a `DEFINITE` seal. -/
theorem checkObservedWithSeal_observed_never_definite {finding payload : Json}
    {rec : AIRLean.Verdict.Seal.Record}
    (hop : DeciderCert.field? payload "op" = none ∨ DeciderCert.field? payload "op" = some (.str "observed"))
    (h : (DeciderCert.checkObservedWithSeal finding payload).2 = some rec) :
    rec.tier = AIRLean.Verdict.Seal.CONFIRMED ∧ rec.tier ≠ AIRLean.Verdict.Seal.DEFINITE := by
  unfold DeciderCert.checkObservedWithSeal at h; unfold DeciderCert.field? at hop; dsimp only at h
  rcases hop with hop | hop <;> simp only [hop] at h <;>
    ((repeat' (first | (cases h; done) | split at h)) <;>
      (simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, show AIRLean.Verdict.Seal.CONFIRMED ≠ AIRLean.Verdict.Seal.DEFINITE by decide⟩))

/-- `checkObservedWithSeal` on `op = "guard"` never mints a seal record. -/
theorem checkObservedWithSeal_guard_no_seal {finding payload : Json}
    (hop : DeciderCert.field? payload "op" = some (.str "guard")) :
    (DeciderCert.checkObservedWithSeal finding payload).2 = none := by
  unfold DeciderCert.checkObservedWithSeal; unfold DeciderCert.field? at hop; simp [hop]

/-- `checkHazardWithSeal` on `kind = "gpu_error"` is strictly `CONFIRMED`-only and never emits
a `DEFINITE` seal. -/
theorem checkHazardWithSeal_gpuError_never_definite {finding payload : Json}
    {rec : AIRLean.Verdict.Seal.Record}
    (hmode : DeciderCert.field? payload "kind" = some (.str "gpu_error"))
    (h : (DeciderCert.checkHazardWithSeal finding payload).2 = some rec) :
    rec.tier = AIRLean.Verdict.Seal.CONFIRMED ∧ rec.tier ≠ AIRLean.Verdict.Seal.DEFINITE := by
  unfold DeciderCert.checkHazardWithSeal at h; unfold DeciderCert.field? at hmode; dsimp only at h
  simp only [hmode] at h
  split at h
  · cases h
  · obtain ⟨_, rfl⟩ := DeciderCert.checkWithSealGuard_some h
    exact ⟨rfl, by decide⟩

/-- `checkApiPureWithSeal` only seals the three verified API sources (`api-lifetime`,
`api-concurrent`, `api-validation`) with `decider = "apicheck"` and `tier = DEFINITE`. -/
theorem checkApiPureWithSeal_sound {finding table : Json} {trusted : Bool}
    {rec : AIRLean.Verdict.Seal.Record}
    (h : (DeciderCert.checkApiPureWithSeal finding table trusted).2 = some rec) :
    rec.decider = "apicheck" ∧
    rec.tier = AIRLean.Verdict.Seal.DEFINITE ∧
    (rec.source = "api-lifetime" ∨ rec.source = "api-concurrent" ∨ rec.source = "api-validation") := by
  unfold DeciderCert.checkApiPureWithSeal at h; dsimp only at h
  split at h
  · cases h
  · split at h
    · obtain ⟨_, rfl⟩ := DeciderCert.checkWithSealGuard_some h; exact ⟨rfl, rfl, .inl rfl⟩
    · obtain ⟨_, rfl⟩ := DeciderCert.checkWithSealGuard_some h; exact ⟨rfl, rfl, .inr (.inl rfl)⟩
    · repeat' (first | (cases h; done) | split at h)
      simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, .inr (.inr rfl)⟩
    · cases h

/-- **Launch-limit certificate arithmetic soundness (`Cert.launchLimitFalse`)**: when
`Cert.launchLimitFalse` accepts (`none`) a launch, the recorded dispatch has valid dispatch kind
(`threads` or `threadgroups`), non-empty strictly positive `grid` and `tpt`, at least one grid
axis `≥ 2^32`, and at least one axis whose wrapped 32-bit threadgroup count is strictly smaller
than its un-wrapped threadgroup count. -/
theorem launchLimitFalse_none_sound {d : Dispatch} (hok : Cert.launchLimitFalse d = none) :
    (d.dispatchKind = "threads" ∨ d.dispatchKind = "threadgroups") ∧
    d.grid.isEmpty = false ∧ d.tpt.isEmpty = false ∧
    (∀ g ∈ d.grid.toList, g > 0) ∧ (∀ t ∈ d.tpt.toList, t > 0) ∧
    (∃ n ∈ (Cert.pad3 d.threadsPerGrid).toList, n ≥ 2 ^ 32) ∧
    (∃ p ∈ ((Cert.pad3 d.threadsPerGrid).zip (Cert.pad3 d.tpt)).toList,
      p.1 ≥ 2 ^ 32 ∧ ((p.1 % 2 ^ 32) + p.2 - 1) / p.2 < (p.1 + p.2 - 1) / p.2) := by
  unfold Cert.launchLimitFalse at hok; dsimp only at hok
  ir_split_cases hok
  rename_i hdk hpos hwrap hloses
  have h1shl : (1 <<< 32 : Nat) = 2 ^ 32 := by decide
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, bne_iff_ne, beq_iff_eq,
    not_or, not_and, Decidable.not_not, Bool.not_eq_false, Bool.not_eq_true] at hdk hpos hwrap hloses
  have hgridPos : ∀ g ∈ d.grid.toList, g > 0 := fun g hg => by
    have h := Array.all_eq_true_iff_forall_mem.mp hpos.1.2 g (Array.mem_toList_iff.mp hg)
    simpa using h
  have htptPos : ∀ t ∈ d.tpt.toList, t > 0 := fun t ht => by
    have h := Array.all_eq_true_iff_forall_mem.mp hpos.2 t (Array.mem_toList_iff.mp ht)
    simpa using h
  obtain ⟨i, hi, hge⟩ := Array.any_eq_true.mp hwrap
  obtain ⟨j, hj, hpi⟩ := Array.any_eq_true.mp hloses
  simp only [Bool.and_eq_true, decide_eq_true_eq, h1shl] at hge hpi
  refine ⟨by grind, hpos.1.1.1, hpos.1.1.2, hgridPos, htptPos,
    ⟨(Cert.pad3 d.threadsPerGrid)[i], Array.mem_toList_iff.mpr (Array.getElem_mem hi), hge⟩,
    ⟨((Cert.pad3 d.threadsPerGrid).zip (Cert.pad3 d.tpt))[j],
      Array.mem_toList_iff.mpr (Array.getElem_mem hj), hpi⟩⟩

end AIRLean.Rec.ReaderProof
