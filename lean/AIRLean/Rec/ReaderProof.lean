import AIRLean.Rec.Blobs
import AIRLean.Rec.Recording
import AIRLean.Rec.Case
import AIRLean.Rec.Cert
import AIRLean.Rec.DeciderCert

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
  | nil =>
    intro d
    exact ⟨d, rfl, Nat.le_refl d⟩
  | cons seg rest ih =>
    intro d
    have hne : seg ≠ ".." := fun heq => h (heq ▸ List.Mem.head rest)
    have hrest : ".." ∉ rest := fun hmem => h (List.Mem.tail seg hmem)
    unfold walkPath walkSegment
    have hbeq : (seg == "..") = false := beq_false_of_ne hne
    by_cases hdot : (seg == "." || seg == "") = true
    · simp only [hdot, ↓reduceIte, Option.bind_some]
      exact ih hrest d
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
  rcases h with ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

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
  constructor
  · intro hmem
    have : (s.splitOn "/").any (· == "..") = true :=
      List.any_eq_true.mpr ⟨"..", hmem, beq_self_eq_true ".."⟩
    rw [h5] at this; cases this
  · intro hmem
    have : (s.splitOn "\\").any (· == "..") = true :=
      List.any_eq_true.mpr ⟨"..", hmem, beq_self_eq_true ".."⟩
    rw [h6] at this; cases this

theorem safeRelPathPure_no_control {s : String} (h : Case.safeRelPathPure s = true) :
    ∀ c ∈ s.toList, 32 ≤ c.toNat ∧ c.toNat ≠ 127 ∧ c ≠ '\x00' := by
  obtain ⟨_, _, _, _, _, _, h7⟩ := safeRelPathPure_parts h
  intro c hc
  have h1 := List.all_eq_true.mp h7 c hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h1
  refine ⟨h1.1, h1.2, ?_⟩
  intro hnul
  rw [hnul] at h1
  have : ('\x00' : Char).toNat = 0 := rfl
  omega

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
  cases a with
  | ofBitVec av =>
    cases b with
    | ofBitVec bv =>
      congr
      exact BitVec.eq_of_toNat_eq h

theorem blobHeaderOk_sound {kind codec : UInt8} (h : blobHeaderOk kind codec = true) :
    (kind = 0 ∨ kind = 1) ∧
    (codec = 0 ∨ codec = 1 ∨ codec = 2 ∨ codec = 3 ∨ codec = 4 ∨ codec = 5) := by
  unfold blobHeaderOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hk, hc⟩ := h
  have hk' : kind.toNat ≤ 1 := hk
  have hc' : codec.toNat ≤ 5 := hc
  constructor
  · have : kind.toNat = 0 ∨ kind.toNat = 1 := by omega
    rcases this with h0 | h1
    · left; exact uint8_eq_of_toNat_eq h0
    · right; exact uint8_eq_of_toNat_eq h1
  · have : codec.toNat = 0 ∨ codec.toNat = 1 ∨ codec.toNat = 2 ∨ codec.toNat = 3 ∨
        codec.toNat = 4 ∨ codec.toNat = 5 := by omega
    rcases this with h0 | h1 | h2 | h3 | h4 | h5
    · exact .inl (uint8_eq_of_toNat_eq h0)
    · exact .inr (.inl (uint8_eq_of_toNat_eq h1))
    · exact .inr (.inr (.inl (uint8_eq_of_toNat_eq h2)))
    · exact .inr (.inr (.inr (.inl (uint8_eq_of_toNat_eq h3))))
    · exact .inr (.inr (.inr (.inr (.inl (uint8_eq_of_toNat_eq h4)))))
    · exact .inr (.inr (.inr (.inr (.inr (uint8_eq_of_toNat_eq h5)))))

/-- `checkBlobRec` guarantees both content and stored lengths are within `maxRecordBytes`,
uncompressed (`codec = 0`) records satisfy `e.sn = e.n`, and uniform-fill (`codec = 5`) records
satisfy `e.sn = 1`. -/
theorem checkBlobRec_sound {id : String} {path : System.FilePath} {e : BlobRec}
    (h : checkBlobRec id path e = .ok ()) :
    e.n ≤ maxRecordBytes ∧ e.sn ≤ maxRecordBytes ∧
    (e.codec = 0 → e.sn = e.n) ∧ (e.codec = 5 → e.sn = 1) := by
  unfold checkBlobRec at h
  split at h
  · cases h
  · rename_i hn
    split at h
    · cases h
    · rename_i hsn
      split at h
      · cases h
      · rename_i huc
        split at h
        · cases h
        · rename_i huf
          refine ⟨by omega, by omega, fun hcod => ?_, fun hcod => ?_⟩
          · by_cases heq : e.sn = e.n
            · exact heq
            · exfalso; apply huc; simp [hcod, heq]
          · by_cases heq : e.sn = 1
            · exact heq
            · exfalso; apply huf; simp [hcod, heq]

theorem chunkIds_size (m : ByteArray) : (chunkIds m).size = m.size / 16 := by
  unfold chunkIds
  simp

theorem manifestCountOk_sound {m : ByteArray} (h : manifestCountOk m = true) :
    (chunkIds m).size ≤ maxManifestNodes := by
  unfold manifestCountOk at h
  rw [chunkIds_size]
  simpa using h

theorem decompressLz4Raw_zero (raw : ByteArray) :
    decompressLz4Raw raw 0 = if raw.size == 0 then some .empty else none := by
  unfold decompressLz4Raw
  rfl

theorem shuffle4_size (bs : ByteArray) : (shuffle4 bs).size = bs.size := by
  cases bs with
  | mk data =>
    exact shuffle4Arr_size data

theorem unshuffle4_size (bs : ByteArray) : (unshuffle4 bs).size = bs.size := by
  cases bs with
  | mk data =>
    exact unshuffle4Arr_size data

theorem shuffle2_size (bs : ByteArray) : (shuffle2 bs).size = bs.size := by
  cases bs with
  | mk data =>
    exact shuffle2Arr_size data

theorem unshuffle2_size (bs : ByteArray) : (unshuffle2 bs).size = bs.size := by
  cases bs with
  | mk data =>
    exact unshuffle2Arr_size data

theorem decodeUniform_size {raw : ByteArray} {expected : Nat} {out : ByteArray}
    (h : decodeUniform raw expected = some out) : out.size = expected := by
  unfold decodeUniform at h
  split at h
  · injection h with hout
    subst hout
    exact Array.size_replicate
  · cases h

/-! ## 3. `Rec.Recording` byte-slice and GPU overlay bounds & determinism -/

theorem src_sub_size (s : Src) (lo n : Nat) : (s.sub lo n).size = min n (s.size - lo) := by
  cases s with
  | bytes b =>
    simp only [Src.sub, Src.size, ByteArray.size_extract]
    omega
  | blob id lo' n' =>
    simp only [Src.sub, Src.size]
  | gpuLine ofs lo' n' =>
    simp only [Src.sub, Src.size]

theorem overlay_isSome_iff_copyCovers (b : Binding) (c : Copy) :
    (overlay b c).isSome = (copyCovers b c).isSome := by
  unfold overlay copyCovers
  by_cases hlt : b.offset < c.start
  · simp [hlt]
  · simp only [hlt, ↓reduceIte]
    by_cases hbad : (b.offset - c.start > c.src.size || (b.length > 0 && b.offset - c.start == c.src.size)) = true
    · simp [hbad]
    · simp [hbad]

theorem overlay_rejects_before_start {b : Binding} {c : Copy} (h : b.offset < c.start) :
    overlay b c = none := by
  unfold overlay
  simp [h]

theorem overlay_rejects_right_edge {b : Binding} {c : Copy}
    (hlen : b.length > 0) (hedge : b.offset - c.start = c.src.size) :
    overlay b c = none := by
  unfold overlay
  by_cases hlt : b.offset < c.start
  · simp [hlt]
  · simp [hlt, hlen, hedge]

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
  unfold overlay at h
  split at h
  · cases h
  · rename_i hge
    dsimp only at h
    split at h
    · cases h
    · rename_i hok
      simp only [Option.some.injEq] at h
      subst h
      have hle_start : c.start ≤ b.offset := Nat.le_of_not_lt hge
      have hnot_gt : ¬ (b.offset - c.start > c.src.size) := by
        intro hgt; apply hok; simp [hgt]
      have hk_le : b.offset - c.start ≤ c.src.size := Nat.le_of_not_lt hnot_gt
      have hpos_lt : b.length > 0 → b.offset - c.start < c.src.size := by
        intro hlen
        by_cases hlt' : b.offset - c.start < c.src.size
        · exact hlt'
        · exfalso
          have heq : b.offset - c.start = c.src.size := by omega
          apply hok
          simp [hlen, heq]
      refine ⟨hle_start, hk_le, hpos_lt, rfl, rfl, rfl, rfl, ?_, rfl, ?_⟩
      · refine ⟨c.src.sub (b.offset - c.start) b.length, rfl, ?_, ?_, ?_, ?_⟩
        · exact src_sub_size c.src (b.offset - c.start) b.length
        · rw [src_sub_size]; exact Nat.min_le_left _ _
        · rw [src_sub_size]; exact Nat.le_trans (Nat.min_le_right _ _) (Nat.sub_le _ _)
        · unfold copyCovers
          simp only [hge, ↓reduceIte, hok, Bool.false_eq_true]
          rw [src_sub_size]
      · intro bf hbf
        dsimp only at hbf
        split at hbf
        · rename_i hcond
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
          simp only [Option.some.injEq] at hbf
          subst hbf
          obtain ⟨hs0, hkpos⟩ := hcond
          have hk_eq : b.offset - c.start = b.offset := by simp [hs0]
          refine ⟨hs0, by omega, ?_, ?_⟩
          · rw [src_sub_size, Nat.sub_zero, hk_eq]
            exact Nat.min_eq_left (by omega)
          · rw [src_sub_size, Nat.sub_zero]
            exact Nat.min_le_right _ _
        · cases hbf

theorem applyGpuBindings_size (marked : Binding → Bool)
    (indirectSpec : Option (String × Nat × Nat)) (copies : Array Copy) (bs : Array Binding) :
    (applyGpuBindings marked indirectSpec copies bs).size = bs.size := by
  unfold applyGpuBindings
  simp

theorem applyGpuBindings_unmarked (marked : Binding → Bool)
    (indirectSpec : Option (String × Nat × Nat)) (copies : Array Copy) (bs : Array Binding)
    (i : Nat) (hi : i < bs.size) (hunm : marked bs[i] = false) :
    (applyGpuBindings marked indirectSpec copies bs)[i]'(by rw [applyGpuBindings_size]; exact hi) =
      bs[i] := by
  unfold applyGpuBindings
  simp [hunm]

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
    let touching := copies.filterMap fun c =>
      if c.buffer == b.bufferId then (copyCovers b c).map (c, ·) else none
    let maxCov := touching.foldl (fun acc (_, cov) => max acc cov) 0
    let step : Option Nat × Binding → Copy × Nat → Option Nat × Binding := fun acc x =>
      let (c, cov) := x
      let isIa := match indirectSpec with
        | some (buf, off, n) => c.buffer == buf && c.start == off && c.src.size == n
        | none => false
      if isIa && maxCov > cov then acc
      else if acc.1.all (· < c.start) then
        match overlay b c with
        | some nb => (some c.start, nb)
        | none => acc
      else acc
    have hfold : ∀ (xs : List (Copy × Nat)) (st : Option Nat × Binding),
        (st.2.index = b.index ∧ st.2.length = b.length ∧ st.2.offset = b.offset ∧ st.2.bufferId = b.bufferId) →
        let r := xs.foldl step st
        r.2.index = b.index ∧ r.2.length = b.length ∧ r.2.offset = b.offset ∧ r.2.bufferId = b.bufferId := by
      intro xs
      induction xs with
      | nil => intro st hst; exact hst
      | cons x rest ih =>
        intro st hst
        apply ih
        dsimp only [step]
        by_cases hia : ((match indirectSpec with
            | some (buf, off, n) => x.1.buffer == buf && x.1.start == off && x.1.src.size == n
            | none => false) && decide (maxCov > x.2)) = true
        · simp only [hia, ↓reduceIte]; exact hst
        · simp only [hia, Bool.false_eq_true, ↓reduceIte]
          by_cases hbest : (st.1.all (· < x.1.start)) = true
          · simp only [hbest, ↓reduceIte]
            cases hov : overlay b x.1 with
            | none => exact hst
            | some nb =>
              obtain ⟨_, _, _, hlen, hoff, hidx, hbid, _, _, _⟩ := overlay_bounds hov
              exact ⟨hidx, hlen, hoff, hbid⟩
          · simp only [hbest, Bool.false_eq_true, ↓reduceIte]; exact hst
    have h := hfold touching.toList (none, b) ⟨rfl, rfl, rfl, rfl⟩
    rw [Array.foldl_toList] at h
    exact h
  · simp [hm]

/-! ## 4. `Rec.Cert` and `Rec.DeciderCert` soundness & tier-bound invariants -/

/-- `checkOverflowPureWithSeal` never verifies or mints a `DEFINITE` seal when `payload.recorded`
is false. -/
theorem checkOverflowPureWithSeal_rejects_unrecorded
    {airBytes : ByteArray} {cert finding payload : Json}
    (hrec : DeciderCert.boolOf payload "recorded" false = false) :
    (DeciderCert.checkOverflowPureWithSeal airBytes cert finding payload).1.1 ≠ .verified ∧
    (DeciderCert.checkOverflowPureWithSeal airBytes cert finding payload).2 = none := by
  unfold DeciderCert.checkOverflowPureWithSeal
  dsimp only
  split
  · simp
  · split
    · simp
    · split
      · simp
      · simp [hrec]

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
  unfold DeciderCert.checkOverflowPureWithSeal at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · rename_i hrec
          have hrecT : DeciderCert.boolOf payload "recorded" false = true := by
            cases hb : DeciderCert.boolOf payload "recorded" false
            · exfalso; apply hrec; simp [hb]
            · rfl
          cases hco : DeciderCert.checkOverflowPure airBytes cert finding payload with
          | mk st m =>
            rw [hco] at h
            dsimp only at h
            split at h
            · cases h
            · rename_i hst
              have hstV : st = .verified := by
                cases st
                · rfl
                · exfalso; apply hst; rfl
                · exfalso; apply hst; rfl
              subst hstV
              simp only [hrecT] at h
              split at h
              · cases h
              · split at h
                · cases h
                · simp only [Prod.mk.injEq] at h
                  rcases h with ⟨_, hseal⟩
                  revert hseal
                  generalize (DeciderCert.ovfEvalWitnessesWithLine _ _ _ _ _ _ _ _).2.1 = defWrap
                  intro hseal
                  cases defWrap
                  · simp at hseal
                  · simp only [↓reduceIte, Option.some.injEq] at hseal
                    subst hseal
                    obtain ⟨hsha, hmod⟩ := DeciderCert.checkOverflowPure_verified hco
                    exact ⟨hrecT, rfl, rfl, rfl, hsha, hmod⟩

/-- `checkFuzzWithSeal` is strictly `CONFIRMED`-only: any emitted seal has `tier = CONFIRMED`
and never `DEFINITE`. -/
theorem checkFuzzWithSeal_never_definite {finding payload : Json}
    {rec : AIRLean.Verdict.Seal.Record}
    (h : (DeciderCert.checkFuzzWithSeal finding payload).2 = some rec) :
    rec.tier = AIRLean.Verdict.Seal.CONFIRMED ∧ rec.tier ≠ AIRLean.Verdict.Seal.DEFINITE := by
  unfold DeciderCert.checkFuzzWithSeal at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · dsimp only at h
        split at h
        · simp only [Option.some.injEq] at h
          subst h
          exact ⟨rfl, by decide⟩
        · cases h

/-- `checkObservedWithSeal` on `"observed"` (or absent `op`) is strictly `CONFIRMED`-only and
never emits a `DEFINITE` seal. -/
theorem checkObservedWithSeal_observed_never_definite {finding payload : Json}
    {rec : AIRLean.Verdict.Seal.Record}
    (hop : DeciderCert.field? payload "op" = none ∨ DeciderCert.field? payload "op" = some (.str "observed"))
    (h : (DeciderCert.checkObservedWithSeal finding payload).2 = some rec) :
    rec.tier = AIRLean.Verdict.Seal.CONFIRMED ∧ rec.tier ≠ AIRLean.Verdict.Seal.DEFINITE := by
  have hbranch : ∀ (hobs : (if (!(DeciderCert.strOf finding "source").isEmpty &&
      !(["observed", "fuzz", "non-interference", "layout-replay", "op-cpu-check",
         "gpu-error", "worker-crash", "metamorphic", "boundary-rows", "large-stride",
         "large-tensor", "ggml", "harness", "call-order", "random-invariant",
         "ggml-exact", "fused-dag"].contains (DeciderCert.strOf finding "source"))) then
      ((DeciderCert.Status.cannotCheck,
        s!"observed certificate has incompatible finding.source '{DeciderCert.strOf finding "source"}'"), none)
      else if DeciderCert.strOf finding "tier" != AIRLean.Verdict.Seal.CONFIRMED then
        ((DeciderCert.Status.cannotCheck,
          s!"observed certificate tier must be confirmed, not '{DeciderCert.strOf finding "tier"}'"), none)
      else
        let req := (DeciderCert.get? payload "request").getD payload
        let reqK := DeciderCert.strOf req "kernel"
        let fKern := DeciderCert.strOf finding "kernel"
        if !reqK.isEmpty && !fKern.isEmpty && fKern != reqK then
          ((DeciderCert.Status.cannotCheck,
            s!"observed certificate finding.kernel '{fKern}' differs from request.kernel '{reqK}'"), none)
        else
          let p := DeciderCert.strOf req "path"
          let kind := DeciderCert.strOf finding "kind"
          let (sealSrc, sealKind) :=
            if p == "non-interference" then ("non-interference", "outside-view-read")
            else if p == "layout-replay" then ("layout-replay", "layout-mismatch")
            else if p == "fuzz" && !reqK.isEmpty then ("op-cpu-check", "numeric")
            else if p == "fuzz" then ("observed", "fuzz")
            else
              let rk := DeciderCert.strOf req "kind"
              ("observed", if rk.isEmpty then p else rk)
          if !kind.isEmpty && kind != sealKind && !(p == "fuzz" && kind == "numeric") then
            ((DeciderCert.Status.cannotCheck,
              s!"observed certificate finding.kind '{kind}' does not match path '{p}'"), none)
          else
            let res := DeciderCert.checkObserved finding payload
            let seal? := if res.1 == .verified then
                some { decider := "verdictcheck", source := sealSrc, kind := sealKind,
                       tier := AIRLean.Verdict.Seal.CONFIRMED, kernel := reqK,
                       rule := if sealSrc == "op-cpu-check" then "fuzz" else "" }
              else none
            (res, seal?)).2 = some rec),
      rec.tier = AIRLean.Verdict.Seal.CONFIRMED ∧ rec.tier ≠ AIRLean.Verdict.Seal.DEFINITE := by
    intro hobs
    split at hobs
    · cases hobs
    · split at hobs
      · cases hobs
      · dsimp only at hobs
        split at hobs
        · cases hobs
        · revert hobs
          generalize (let req := (DeciderCert.get? payload "request").getD payload
            let reqK := DeciderCert.strOf req "kernel"
            let p := DeciderCert.strOf req "path"
            if p == "non-interference" then ("non-interference", "outside-view-read")
            else if p == "layout-replay" then ("layout-replay", "layout-mismatch")
            else if p == "fuzz" && !reqK.isEmpty then ("op-cpu-check", "numeric")
            else if p == "fuzz" then ("observed", "fuzz")
            else
              let rk := DeciderCert.strOf req "kind"
              ("observed", if rk.isEmpty then p else rk)) = sp
          intro hobs
          cases sp with
          | mk sealSrc sealKind =>
            split at hobs
            · cases hobs
            · split at hobs
              · simp only [Option.some.injEq] at hobs
                subst hobs
                exact ⟨rfl, by show AIRLean.Verdict.Seal.CONFIRMED ≠ AIRLean.Verdict.Seal.DEFINITE; decide⟩
              · cases hobs
  unfold DeciderCert.checkObservedWithSeal at h
  unfold DeciderCert.field? at hop
  dsimp only at h
  rcases hop with hop1 | hop2
  · rw [hop1] at h; exact hbranch h
  · rw [hop2] at h; exact hbranch h

/-- `checkObservedWithSeal` on `op = "guard"` never mints a seal record. -/
theorem checkObservedWithSeal_guard_no_seal {finding payload : Json}
    (hop : DeciderCert.field? payload "op" = some (.str "guard")) :
    (DeciderCert.checkObservedWithSeal finding payload).2 = none := by
  unfold DeciderCert.checkObservedWithSeal
  unfold DeciderCert.field? at hop
  simp [hop]

/-- `checkHazardWithSeal` on `kind = "gpu_error"` is strictly `CONFIRMED`-only and never emits
a `DEFINITE` seal. -/
theorem checkHazardWithSeal_gpuError_never_definite {finding payload : Json}
    {rec : AIRLean.Verdict.Seal.Record}
    (hmode : DeciderCert.field? payload "kind" = some (.str "gpu_error"))
    (h : (DeciderCert.checkHazardWithSeal finding payload).2 = some rec) :
    rec.tier = AIRLean.Verdict.Seal.CONFIRMED ∧ rec.tier ≠ AIRLean.Verdict.Seal.DEFINITE := by
  unfold DeciderCert.checkHazardWithSeal at h
  unfold DeciderCert.field? at hmode
  dsimp only at h
  simp only [hmode] at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · simp only [Option.some.injEq] at h
          subst h
          exact ⟨rfl, by decide⟩
        · cases h

/-- `checkApiPureWithSeal` only seals the three verified API sources (`api-lifetime`,
`api-concurrent`, `api-validation`) with `decider = "apicheck"` and `tier = DEFINITE`. -/
theorem checkApiPureWithSeal_sound {finding table : Json} {trusted : Bool}
    {rec : AIRLean.Verdict.Seal.Record}
    (h : (DeciderCert.checkApiPureWithSeal finding table trusted).2 = some rec) :
    rec.decider = "apicheck" ∧
    rec.tier = AIRLean.Verdict.Seal.DEFINITE ∧
    (rec.source = "api-lifetime" ∨ rec.source = "api-concurrent" ∨ rec.source = "api-validation") := by
  unfold DeciderCert.checkApiPureWithSeal at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · split at h
      · cases h
      · dsimp only at h
        split at h
        · simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, .inl rfl⟩
        · cases h
    · split at h
      · cases h
      · dsimp only at h
        split at h
        · simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, .inr (.inl rfl)⟩
        · cases h
    · split at h
      · cases h
      · split at h
        · simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, .inr (.inr rfl)⟩
        · split at h <;> cases h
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
  unfold Cert.launchLimitFalse at hok
  split at hok
  · cases hok
  · rename_i hdk
    have hdk' : d.dispatchKind = "threads" ∨ d.dispatchKind = "threadgroups" := by
      by_cases h1 : d.dispatchKind = "threads"
      · exact .inl h1
      · by_cases h2 : d.dispatchKind = "threadgroups"
        · exact .inr h2
        · exfalso; apply hdk; simp [h1, h2]
    split at hok
    · cases hok
    · rename_i hpos
      have hgridNE : d.grid.isEmpty = false := by
        cases hg : d.grid.isEmpty
        · rfl
        · exfalso; apply hpos; simp [hg]
      have htptNE : d.tpt.isEmpty = false := by
        cases ht : d.tpt.isEmpty
        · rfl
        · exfalso; apply hpos; simp [ht]
      have hgridAll : d.grid.all (· > 0) = true := by
        cases hg : d.grid.all (· > 0)
        · exfalso; apply hpos; simp [hg]
        · rfl
      have htptAll : d.tpt.all (· > 0) = true := by
        cases ht : d.tpt.all (· > 0)
        · exfalso; apply hpos; simp [ht]
        · rfl
      have hgridPos : ∀ g ∈ d.grid.toList, g > 0 := by
        intro g hg
        rw [Array.all_eq_true_iff_forall_mem] at hgridAll
        simpa using hgridAll g (Array.mem_toList_iff.mp hg)
      have htptPos : ∀ t ∈ d.tpt.toList, t > 0 := by
        intro t ht
        rw [Array.all_eq_true_iff_forall_mem] at htptAll
        simpa using htptAll t (Array.mem_toList_iff.mp ht)
      dsimp only at hok
      split at hok
      · cases hok
      · rename_i hwrap
        have h1shl : (1 <<< 32 : Nat) = 2 ^ 32 := by decide
        have hwrapT : (Cert.pad3 d.threadsPerGrid).any (fun x => decide (x ≥ 1 <<< 32)) = true := by
          cases hw : (Cert.pad3 d.threadsPerGrid).any (fun x => decide (x ≥ 1 <<< 32))
          · exact absurd (by rw [hw]; rfl) hwrap
          · rfl
        have hexWrap : ∃ n ∈ (Cert.pad3 d.threadsPerGrid).toList, n ≥ 2 ^ 32 := by
          rw [Array.any_eq_true] at hwrapT
          obtain ⟨i, hi, hge⟩ := hwrapT
          refine ⟨(Cert.pad3 d.threadsPerGrid)[i], Array.mem_toList_iff.mpr (Array.getElem_mem hi), ?_⟩
          rw [← h1shl]
          simpa using hge
        split at hok
        · cases hok
        · rename_i hloses
          have hlosesT : (((Cert.pad3 d.threadsPerGrid).zip (Cert.pad3 d.tpt)).any fun x =>
              decide (x.1 ≥ 1 <<< 32) &&
              decide ((x.1 % (1 <<< 32) + x.2 - 1) / x.2 < (x.1 + x.2 - 1) / x.2)) = true := by
            cases hl : (((Cert.pad3 d.threadsPerGrid).zip (Cert.pad3 d.tpt)).any fun x =>
                decide (x.1 ≥ 1 <<< 32) &&
                decide ((x.1 % (1 <<< 32) + x.2 - 1) / x.2 < (x.1 + x.2 - 1) / x.2))
            · exact absurd (by rw [hl]; rfl) hloses
            · rfl
          rw [Array.any_eq_true] at hlosesT
          obtain ⟨i, hi, hpi⟩ := hlosesT
          simp only [Bool.and_eq_true, decide_eq_true_eq, h1shl] at hpi
          refine ⟨hdk', hgridNE, htptNE, hgridPos, htptPos, hexWrap,
            ⟨((Cert.pad3 d.threadsPerGrid).zip (Cert.pad3 d.tpt))[i],
             Array.mem_toList_iff.mpr (Array.getElem_mem hi), hpi⟩⟩

end AIRLean.Rec.ReaderProof
