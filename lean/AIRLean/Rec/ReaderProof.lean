import AIRLean.Rec.Blobs
import AIRLean.Rec.Recording
import AIRLean.Rec.Case
import AIRLean.Rec.Cert
import AIRLean.Rec.DeciderCert
import AIRLean.Api.ApiRulesProofs
import AIRLean.Hazard.HazardRulesProofs
import AIRLean.Overflow.RunNIProofs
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
    s.startsWith "\\" = false :=
  let p := safeRelPathPure_parts h; ⟨p.2.1, p.2.2.1, p.2.2.2.1⟩

theorem safeRelPathPure_no_parent_traversal {s : String} (h : Case.safeRelPathPure s = true) :
    ".." ∉ s.splitOn "/" ∧ ".." ∉ s.splitOn "\\" := by
  have ⟨_, _, _, _, h5, h6, _⟩ := safeRelPathPure_parts h
  simp only [List.any_eq_false, beq_iff_eq] at h5 h6
  exact ⟨fun hm => h5 ".." hm rfl, fun hm => h6 ".." hm rfl⟩

theorem safeRelPathPure_no_control {s : String} (h : Case.safeRelPathPure s = true) :
    ∀ c ∈ s.toList, 32 ≤ c.toNat ∧ c.toNat ≠ 127 ∧ c ≠ '\x00' := fun c hc => by
  have h1 := List.all_eq_true.mp (safeRelPathPure_parts h).2.2.2.2.2.2 c hc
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
    (∃ d₂, walkPath 0 (s.splitOn "\\") = some d₂) :=
  let ⟨hnp1, hnp2⟩ := safeRelPathPure_no_parent_traversal h
  let ⟨d₁, hw₁, _⟩ := walkPath_no_parent_never_escapes _ hnp1 0
  let ⟨d₂, hw₂, _⟩ := walkPath_no_parent_never_escapes _ hnp2 0
  let ⟨hrel1, hrel2, hrel3⟩ := safeRelPathPure_relative h
  ⟨safeRelPathPure_nonempty h, hrel1, hrel2, hrel3, safeRelPathPure_no_control h, ⟨d₁, hw₁⟩, ⟨d₂, hw₂⟩⟩

/-! ## 2. `Rec.Blobs` header, record, manifest, and codec bounds -/

private theorem uint8_eq_of_toNat_eq {a b : UInt8} (h : a.toNat = b.toNat) : a = b := by
  cases a; cases b; congr; exact BitVec.eq_of_toNat_eq h

theorem blobHeaderOk_sound {kind codec : UInt8} (h : blobHeaderOk kind codec = true) :
    (kind = 0 ∨ kind = 1) ∧
    (codec = 0 ∨ codec = 1 ∨ codec = 2 ∨ codec = 3 ∨ codec = 4 ∨ codec = 5) := by
  unfold blobHeaderOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le] at h
  have h1 : (1 : UInt8).toNat = 1 := rfl; have h5 : (5 : UInt8).toNat = 5 := rfl
  rw [h1, h5] at h
  have hk : kind.toNat = 0 ∨ kind.toNat = 1 := by omega
  have hc : codec.toNat = 0 ∨ codec.toNat = 1 ∨ codec.toNat = 2 ∨ codec.toNat = 3 ∨
      codec.toNat = 4 ∨ codec.toNat = 5 := by omega
  constructor
  · rcases hk with h | h
    · exact .inl (uint8_eq_of_toNat_eq (b := 0) h)
    · exact .inr (uint8_eq_of_toNat_eq (b := 1) h)
  · rcases hc with h | h | h | h | h | h
    · exact .inl (uint8_eq_of_toNat_eq (b := 0) h)
    · exact .inr (.inl (uint8_eq_of_toNat_eq (b := 1) h))
    · exact .inr (.inr (.inl (uint8_eq_of_toNat_eq (b := 2) h)))
    · exact .inr (.inr (.inr (.inl (uint8_eq_of_toNat_eq (b := 3) h))))
    · exact .inr (.inr (.inr (.inr (.inl (uint8_eq_of_toNat_eq (b := 4) h)))))
    · exact .inr (.inr (.inr (.inr (.inr (uint8_eq_of_toNat_eq (b := 5) h)))))

/-- `checkBlobRec` guarantees both content and stored lengths are within `maxRecordBytes`,
uncompressed (`codec = 0`) records satisfy `e.sn = e.n`, and uniform-fill (`codec = 5`) records
satisfy `e.sn = 1`. -/
theorem checkBlobRec_sound {id : String} {path : System.FilePath} {e : BlobRec}
    (h : checkBlobRec id path e = .ok ()) :
    e.n ≤ maxRecordBytes ∧ e.sn ≤ maxRecordBytes ∧
    (e.codec = 0 → e.sn = e.n) ∧ (e.codec = 5 → e.sn = 1) := by
  unfold checkBlobRec at h; ir_split_cases h; ir_norm at *
  refine ⟨by omega, by omega, fun hc => ?_, fun hc => ?_⟩ <;> grind

theorem chunkIds_size (m : ByteArray) : (chunkIds m).size = m.size / 16 := by unfold chunkIds; simp

theorem manifestCountOk_sound {m : ByteArray} (h : manifestCountOk m = true) :
    (chunkIds m).size ≤ maxManifestNodes := by unfold manifestCountOk at h; rw [chunkIds_size]; simpa using h

theorem decompressLz4Raw_zero (raw : ByteArray) :
    decompressLz4Raw raw 0 = if raw.size == 0 then some .empty else none := rfl

theorem permutePlanes_size (a : Array UInt8) (stride count : Nat) (h : stride * count ≤ a.size) :
    (permutePlanes a stride count h).size = a.size := by
  unfold permutePlanes; split <;> simp

theorem permutePlanes_inv (a : Array UInt8) (k q : Nat)
    (h1 : k * q ≤ a.size) (h2 : q * k ≤ (permutePlanes a k q h1).size) :
    permutePlanes (permutePlanes a k q h1) q k h2 = a := by
  have hsz := permutePlanes_size a k q h1
  apply Array.ext
  · rw [permutePlanes_size, hsz]
  · intro i hi1 hi2
    unfold permutePlanes
    by_cases h0 : k * q = 0
    · have h0' : q * k = 0 := by rw [Nat.mul_comm]; exact h0
      simp [h0, h0']
    · have h0' : q * k ≠ 0 := by rw [Nat.mul_comm]; exact h0
      simp only [beq_iff_eq, h0, h0', ↓reduceDIte, Array.getElem_ofFn]
      have hpos : 0 < k * q := Nat.pos_of_ne_zero h0
      have hk : 0 < k := Nat.pos_of_mul_pos_right hpos
      have hq : 0 < q := Nat.pos_of_mul_pos_left hpos
      by_cases hi : i < q * k
      · have hi' : i < k * q := by rwa [Nat.mul_comm]
        have hdiv : i / k < q := Nat.div_lt_of_lt_mul hi'
        have hmod : i % k < k := Nat.mod_lt _ hk
        have hmul : (i % k + 1) * q ≤ k * q := Nat.mul_le_mul_right q hmod
        rw [Nat.add_mul, Nat.one_mul] at hmul
        have hj : i % k * q + i / k < k * q := by omega
        simp only [hi, ↓reduceDIte, hj]
        have hjmod : (i % k * q + i / k) % q = i / k := by
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hdiv]
        have hjdiv : (i % k * q + i / k) / q = i % k := by
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt hdiv, Nat.zero_add]
        have hidx : (i % k * q + i / k) % q * k + (i % k * q + i / k) / q = i := by
          rw [hjmod, hjdiv, Nat.mul_comm]; exact Nat.div_add_mod i k
        simp only [hidx]
      · have hi' : ¬i < k * q := by rwa [Nat.mul_comm]
        simp only [hi, hi', ↓reduceDIte]

theorem shuffle4_size (bs : ByteArray) : (shuffle4 bs).size = bs.size :=
  permutePlanes_size bs.data 4 (bs.size / 4) (Nat.mul_div_le _ 4)

theorem unshuffle4_size (bs : ByteArray) : (unshuffle4 bs).size = bs.size :=
  permutePlanes_size bs.data (bs.size / 4) 4 (Nat.div_mul_le_self _ 4)

theorem shuffle2_size (bs : ByteArray) : (shuffle2 bs).size = bs.size :=
  permutePlanes_size bs.data 2 (bs.size / 2) (Nat.mul_div_le _ 2)

theorem unshuffle2_size (bs : ByteArray) : (unshuffle2 bs).size = bs.size :=
  permutePlanes_size bs.data (bs.size / 2) 2 (Nat.div_mul_le_self _ 2)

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
  unfold overlay copyCovers; cases copyOffset? b c <;> rfl

theorem overlay_rejects_before_start {b : Binding} {c : Copy} (h : b.offset < c.start) :
    overlay b c = none := by
  unfold overlay copyOffset?; simp [h]

theorem overlay_rejects_right_edge {b : Binding} {c : Copy}
    (hlen : b.length > 0) (hedge : b.offset - c.start = c.src.size) :
    overlay b c = none := by
  unfold overlay copyOffset?
  by_cases hlt : b.offset < c.start <;> simp [hlt, hlen, hedge]

/-- **GPU overlay slice-bounds soundness**. -/
theorem overlay_bounds {b nb : Binding} {c : Copy} (h : overlay b c = some nb) :
    c.start ≤ b.offset ∧ b.offset - c.start ≤ c.src.size ∧
    (b.length > 0 → b.offset - c.start < c.src.size) ∧
    nb.length = b.length ∧ nb.offset = b.offset ∧ nb.index = b.index ∧ nb.bufferId = b.bufferId ∧
    (∃ d, nb.data = some d ∧ d.size = min b.length (c.src.size - (b.offset - c.start)) ∧
      d.size ≤ b.length ∧ d.size ≤ c.src.size ∧ copyCovers b c = some d.size) ∧
    nb.valid = c.unordered.isEmpty ∧
    (∀ bf, nb.before = some bf → c.start = 0 ∧ b.offset > 0 ∧ bf.size = b.offset ∧ bf.size ≤ c.src.size) := by
  unfold overlay at h; rw [Option.map_eq_some_iff] at h
  rcases h with ⟨k, hk, hnb⟩; subst hnb
  unfold copyOffset? at hk; dsimp only at hk
  split at hk; · cases hk
  rename_i hge; split at hk; · cases hk
  rename_i hok; simp only [Option.some.injEq] at hk; subst hk
  have hok' := hok; ir_norm at hok'
  refine ⟨by omega, by omega, by omega, rfl, rfl, rfl, rfl, ?_, rfl, ?_⟩
  · refine ⟨c.src.sub (b.offset - c.start) b.length, rfl, src_sub_size ..,
      by rw [src_sub_size]; omega, by rw [src_sub_size]; omega, ?_⟩
    unfold copyCovers copyOffset?; simp only [hge, ↓reduceIte, hok, Bool.false_eq_true, Option.map_some, src_sub_size]
  · intro bf hbf; dsimp only at hbf; split at hbf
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

end AIRLean.Rec.ReaderProof

namespace AIRLean.Rec.DeciderCert
open Lean AIRLean.Rec AIRLean.JsonUtil

theorem tierAllowed_iff (finding : Json) :
    tierAllowed finding = true ↔
      field? finding "tier" = some (.str "definite") ∨ field? finding "tier" = some (.str "confirmed") := by
  unfold tierAllowed; split <;> simp_all

theorem checkFuzz_verified {payload : Json} {msg : String}
    (h : checkFuzz payload = (.verified, msg)) :
    ∃ req id rest, field? payload "request" = some (.str req) ∧
      (AIRLean.Fuzz.answerAll req).splitOn " " = id :: "confirmed" :: rest := by
  unfold checkFuzz at h; split at h
  · rename_i req hreq; dsimp only at h
    cases hv : fuzzVerdict (AIRLean.Fuzz.answerAll req) <;> rw [hv] at h <;> try cases h
    obtain ⟨id, rest, hs⟩ := (fuzzVerdict_verified_iff _).mp hv
    exact ⟨req, id, rest, hreq, hs⟩
  · cases h

private theorem field?_of_strOf_eq {j : Json} {k s : String} (hs : s ≠ "")
    (h : strOf j k = s) : field? j k = some (.str s) := by
  simp only [strOf, jStr, jStr?] at h
  cases hq : field? j k with
  | none => have hq' : jGet? j k = none := hq; simp [hq'] at h; exact absurd h hs
  | some v =>
    have hq' : jGet? j k = some v := hq; rw [hq'] at h
    cases v <;> simp [asStr?] at h <;> first | (subst h; rfl) | exact absurd h hs

private theorem checkDefiniteAnswer_verified {label src : String} {req : Json} {ans : Json → Json} {msg : String}
    (h : checkDefiniteAnswer label src req ans = (.verified, msg)) :
    field? (ans req) "tier" = some (.str "definite") := by
  unfold checkDefiniteAnswer at h; split at h
  · cases h
  · dsimp only at h; split at h
    · rename_i ht; exact field?_of_strOf_eq (by decide) (beq_iff_eq.mp ht)
    · cases h

theorem checkObserved_verified {finding payload : Json} {msg : String}
    (h : checkObserved finding payload = (.verified, msg)) :
    let req := (field? payload "request").getD payload
    (∃ p r, field? req "path" = some (.str p) ∧ r ∈ AIRLean.Verdict.Observed.rules ∧
      r.1 = p ∧ (∀ c ∈ r.2 req, c.2 = true) ∧
      jsonAppleCode req = false ∧ jsonAppleCode (jGet finding "details") = false ∧
      (p = "fuzz" →
        (match AIRLean.Verdict.get req "missing" with | .arr a => a.isEmpty | _ => false) = true ∧
        ((strOf req "kernel").isEmpty = true ∨
          AIRLean.Verdict.strictInt (AIRLean.Verdict.get req "dispatches_in_call") = some 1))) ∨
    (jsonAppleCode req = false ∧ jsonAppleCode (jGet finding "details") = false ∧
      field? (AIRLean.Verdict.BuildFail.answer req) "tier" = some (.str "definite") ∧
      AIRLean.Verdict.BuildFail.isApple (jStr req "library_path") (jStr req "caller_image") = false ∧
      (AIRLean.Verdict.strictInt (jGet req "exit_code")).getD 0 ≠ 0 ∧
      AIRLean.Verdict.BuildFail.errorMatchesExit (jStr req "error") (jStr req "name") (jStr req "stderr_tail") = true) ∨
    (jsonAppleCode req = false ∧ jsonAppleCode (jGet finding "details") = false ∧
      field? (AIRLean.Verdict.KernelIdentity.answer req) "tier" = some (.str "definite") ∧
      (jStr req "expected_source").isEmpty = false ∧
      (jStr req "pipeline_source").isEmpty = false ∧
      AIRLean.Verdict.KernelIdentity.matchesSource (jStr req "pipeline_source") (jStr req "expected_source") = false ∧
      jBool req "apple" = false ∧ jBool req "lazy" = false ∧ jBool req "ambiguous" = false ∧
      AIRLean.Verdict.KernelIdentity.natOf req "dispatches_in_call" = 1) ∨
    (∃ f, AIRLean.Verdict.Finding.ofJson ((field? payload "finding").getD finding) = .ok f ∧
      (f.tier = AIRLean.Verdict.CONFIRMED ∨ f.tier = AIRLean.Verdict.DEFINITE) ∧
      ((strOf finding "tier").isEmpty = true ∨ strOf finding "tier" = f.tier) ∧
      ((strOf finding "kind").isEmpty = true ∨ strOf finding "kind" = f.kind) ∧
      AIRLean.Verdict.violation f = none ∧
      AIRLean.Verdict.appleCode f = false ∧
      ∃ s r, AIRLean.Verdict.source f = .str s ∧
        ((AIRLean.Verdict.rules.find? fun p => p.1 == s).map Prod.snd) = some r ∧ r f = none) := by
  unfold checkObserved at h; dsimp only at h ⊢
  let req := (field? payload "request").getD payload
  split at h
  · split at h
    · rename_i p hp
      split at h
      · cases h
      · rename_i hf1
        have hf1' : jsonAppleCode req = false ∧ jsonAppleCode (jGet finding "details") = false := by
          simp only [Bool.or_eq_true, not_or] at hf1
          exact ⟨Bool.eq_false_iff.mpr hf1.1, Bool.eq_false_iff.mpr hf1.2⟩
        have hq_gen : ∀ (q : Bool),
            (if (p == "fuzz" && !q) = true then (Status.refuted, "fuzz/op-cpu-check reported missing evidence")
             else if (p == "fuzz" && !(strOf req "kernel").isEmpty &&
                 AIRLean.Verdict.strictInt (AIRLean.Verdict.get req "dispatches_in_call") != some 1) = true then
               (Status.refuted, "op-cpu-check requires dispatches_in_call = 1")
             else match AIRLean.Verdict.Observed.missing p req with
               | some miss =>
                 match observedVerdict miss with
                 | .verified => (.verified, s!"observed rule '{p}' holds (all conditions satisfied)")
                 | .refuted => (.refuted, s!"observed rule '{p}' failed: {", ".intercalate miss}")
                 | .cannotCheck => (.cannotCheck, s!"observed rule '{p}' could not be checked")
               | none => (.cannotCheck, s!"unknown observed path '{p}'")) = (.verified, msg) →
            ∃ r, r ∈ AIRLean.Verdict.Observed.rules ∧ r.1 = p ∧ (∀ c ∈ r.2 req, c.2 = true) ∧
              (p = "fuzz" →
                q = true ∧
                ((strOf req "kernel").isEmpty = true ∨
                  AIRLean.Verdict.strictInt (AIRLean.Verdict.get req "dispatches_in_call") = some 1)) := by
          intro q hq
          by_cases hf2 : (p == "fuzz" && !q) = true
          · simp only [hf2, ↓reduceIte] at hq; cases hq
          · simp only [hf2, Bool.false_eq_true, ↓reduceIte] at hq
            by_cases hf3 : (p == "fuzz" && !(strOf req "kernel").isEmpty &&
                AIRLean.Verdict.strictInt (AIRLean.Verdict.get req "dispatches_in_call") != some 1) = true
            · simp only [hf3, ↓reduceIte] at hq; cases hq
            · simp only [hf3, Bool.false_eq_true, ↓reduceIte] at hq
              cases hmiss : AIRLean.Verdict.Observed.missing p req with
              | none => rw [hmiss] at hq; cases hq
              | some miss =>
                rw [hmiss] at hq; dsimp only at hq
                cases hv : observedVerdict miss <;> rw [hv] at hq <;> try cases hq
                rw [(observedVerdict_verified_iff miss).mp hv] at hmiss
                obtain ⟨r, hr, hrp, hall⟩ := AIRLean.Verdict.Observed.confirmed_all hmiss
                refine ⟨r, hr, hrp, hall, fun hpf => ?_⟩
                subst hpf
                simp only [beq_self_eq_true, Bool.true_and, Bool.not_eq_true',
                  Bool.and_eq_true, bne_iff_ne, not_and, Decidable.not_not] at hf2 hf3
                refine ⟨by cases q <;> simp_all, ?_⟩
                cases hk : (strOf req "kernel").isEmpty
                · right; simp [hk] at hf3; exact hf3
                · left; rfl
        obtain ⟨r, hr, hrp, hall, hfz⟩ := hq_gen _ h
        exact .inl ⟨p, r, hp, hr, hrp, hall, hf1'.1, hf1'.2, hfz⟩
    · cases h
  · split at h
    · cases h
    · rename_i hna
      have hna' : jsonAppleCode req = false ∧ jsonAppleCode (jGet finding "details") = false := by
        simp only [Bool.or_eq_true, not_or] at hna
        exact ⟨Bool.eq_false_iff.mpr hna.1, Bool.eq_false_iff.mpr hna.2⟩
      have ht := checkDefiniteAnswer_verified h
      have hget : ∀ v w a m, jGet? (Json.mkObj [("tier", v), ("why", w), ("apple", a), ("matched_exit", m)]) "tier" = some v :=
        fun _ _ _ _ => rfl
      have hd : (AIRLean.Verdict.BuildFail.decide (jStr req "library_path") (jStr req "caller_image")
          (jStr req "error") (jStr req "name") (jStr req "stderr_tail")
          ((AIRLean.Verdict.strictInt (jGet req "exit_code")).getD 0)).1 = AIRLean.Verdict.DEFINITE := by
        unfold AIRLean.Verdict.BuildFail.answer field? at ht
        rw [hget] at ht; exact Option.some.inj (Json.str.inj (Option.some.inj ht) ▸ rfl)
      exact .inr (.inl ⟨hna'.1, hna'.2, ht, AIRLean.Verdict.BuildFail.build_fail_definite_requires_non_apple_and_exit hd⟩)
  · split at h
    · cases h
    · rename_i hna
      have hna' : jsonAppleCode req = false ∧ jsonAppleCode (jGet finding "details") = false := by
        simp only [Bool.or_eq_true, not_or] at hna
        exact ⟨Bool.eq_false_iff.mpr hna.1, Bool.eq_false_iff.mpr hna.2⟩
      have ht := checkDefiniteAnswer_verified h
      have hget : ∀ v m w, jGet? (Json.mkObj [("tier", v), ("matched", m), ("why", w)]) "tier" = some v :=
        fun _ _ _ => rfl
      have hd : AIRLean.Verdict.KernelIdentity.decide (jStr req "expected_source") (jStr req "pipeline_source")
          (jBool req "lazy") (jBool req "ambiguous") (jBool req "apple")
          (AIRLean.Verdict.KernelIdentity.natOf req "dispatches_in_call") = .definite := by
        unfold AIRLean.Verdict.KernelIdentity.answer field? at ht
        rw [hget] at ht
        have hstr : (AIRLean.Verdict.KernelIdentity.decide (jStr req "expected_source") (jStr req "pipeline_source")
            (jBool req "lazy") (jBool req "ambiguous") (jBool req "apple")
            (AIRLean.Verdict.KernelIdentity.natOf req "dispatches_in_call")).name = "definite" :=
          Json.str.inj (Option.some.inj ht)
        cases ho : AIRLean.Verdict.KernelIdentity.decide (jStr req "expected_source") (jStr req "pipeline_source")
            (jBool req "lazy") (jBool req "ambiguous") (jBool req "apple")
            (AIRLean.Verdict.KernelIdentity.natOf req "dispatches_in_call") <;>
          simp [ho, AIRLean.Verdict.KernelIdentity.Outcome.name] at hstr ⊢
      exact .inr (.inr (.inl ⟨hna'.1, hna'.2, ht, AIRLean.Verdict.KernelIdentity.definite_sound hd⟩))
  · split at h
    · cases h
    · rename_i f hf
      by_cases hnotStrong : (f.tier != AIRLean.Verdict.CONFIRMED && f.tier != AIRLean.Verdict.DEFINITE) = true
      · simp only [hnotStrong, ↓reduceIte] at h; cases h
      · simp only [hnotStrong, Bool.false_eq_true, ↓reduceIte] at h
        have hstrong : f.tier = AIRLean.Verdict.CONFIRMED ∨ f.tier = AIRLean.Verdict.DEFINITE := by
          simp only [Bool.and_eq_true, bne_iff_ne, not_and, Decidable.not_not] at hnotStrong
          by_cases hc : f.tier = AIRLean.Verdict.CONFIRMED
          · exact .inl hc
          · exact .inr (hnotStrong hc)
        by_cases htierBad : (!(strOf finding "tier").isEmpty && strOf finding "tier" != f.tier) = true
        · simp only [htierBad, ↓reduceIte] at h; cases h
        · simp only [htierBad, Bool.false_eq_true, ↓reduceIte] at h
          have htierOk : (strOf finding "tier").isEmpty = true ∨ strOf finding "tier" = f.tier := by
            cases he : (strOf finding "tier").isEmpty
            · right; simp [he] at htierBad; exact htierBad
            · left; rfl
          by_cases hkindBad : (!(strOf finding "kind").isEmpty && strOf finding "kind" != f.kind) = true
          · simp only [hkindBad, ↓reduceIte] at h; cases h
          · simp only [hkindBad, Bool.false_eq_true, ↓reduceIte] at h
            have hkindOk : (strOf finding "kind").isEmpty = true ∨ strOf finding "kind" = f.kind := by
              cases he : (strOf finding "kind").isEmpty
              · right; simp [he] at hkindBad; exact hkindBad
              · left; rfl
            split at h
            · rename_i hv
              exact .inr (.inr (.inr ⟨f, hf, hstrong, htierOk, hkindOk, hv,
                AIRLean.Verdict.violation_none_implies_rule_pass f hstrong hv⟩))
            · cases h
  · cases h

theorem checkApiPure_verified {src kind : String} {table : Json} {trusted : Bool} {msg : String}
    (h : checkApiPure src kind table trusted = (.verified, msg)) :
    (src = "api-lifetime" ∧ trusted = true ∧
      ∃ tr, parseApiTrace table = .ok tr ∧
        ∃ i j f r p,
          (i, j, .definite, f) ∈ AIRLean.ApiRules.uafRows tr ∧
          tr.releases[i]? = some r ∧ r.pending[j]? = some p ∧
          (.definite, f) = AIRLean.ApiRules.uafTier tr (AIRLean.ApiRules.badReads tr) r p) ∨
    (src = "api-concurrent" ∧
      ∃ tiers, (do (← apiRows table "concurrent").mapM fun r => do
        pure (AIRLean.ApiRules.concurrentTier (← natAt r 0) (← natAt r 1)) : Except String _) = .ok tiers ∧
        .definite ∈ tiers) ∨
    (src = "api-validation" ∧
      ∃ msgs, (do (← apiRows table "validation").mapM Json.getStr? : Except String _) = .ok msgs ∧
        ∃ (i : Nat) (m p : String), msgs[i]? = some m ∧ (p, kind) ∈ AIRLean.ApiRules.validation ∧
          AIRLean.ApiRules.isInfix p.toList m.toList = true) := by
  unfold checkApiPure at h
  split at h
  · split at h; · cases h
    cases hparse : parseApiTrace table with
    | error _ => simp [hparse] at h
    | ok tr =>
      simp only [hparse] at h
      split at h
      · rename_i hne
        have hnil : (AIRLean.ApiRules.uafRows tr).filter (fun x => x.2.2.1 == .definite) ≠ [] := by
          intro he; simp [he] at hne
        obtain ⟨⟨i, j, v, f⟩, hmem⟩ := List.exists_mem_of_ne_nil _ hnil
        obtain ⟨hm, hp⟩ := List.mem_filter.mp hmem
        have hv : v = .definite := by simpa using hp
        subst hv
        obtain ⟨r, p, hr, hpend, heq⟩ := AIRLean.ApiRules.uafRows_sound hm
        exact .inl ⟨rfl, by cases trusted <;> simp_all, tr, rfl, i, j, f, r, p, hm, hr, hpend, heq⟩
      · cases h
  · split at h
    · cases h
    · rename_i tiers hparse
      split at h
      · rename_i hany
        obtain ⟨t, ht, heq⟩ := List.any_eq_true.mp hany; rw [beq_iff_eq.mp heq] at ht
        refine .inr (.inl ⟨rfl, tiers, ?_, ht⟩)
        simpa [Functor.map, Except.map, bind, Except.bind, pure, Except.pure] using hparse
      · cases h
  · cases hparse : (do (← apiRows table "validation").mapM Json.getStr? : Except String _) with
    | error _ => simp [hparse] at h
    | ok msgs =>
      simp only [hparse] at h
      split at h
      · rename_i hany
        obtain ⟨⟨i, k⟩, hrow, heq⟩ := List.any_eq_true.mp hany
        have hk : k = kind := beq_iff_eq.mp heq
        subst hk
        obtain ⟨m, hm, p, hp, hinf⟩ := AIRLean.ApiRules.validationRows_sound hrow
        exact .inr (.inr ⟨rfl, msgs, rfl, i, m, p, hm, hp, hinf⟩)
      · cases h
  · cases h

local macro "peel_except" h:ident : tactic =>
  `(tactic| (
    simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at $h:ident
    repeat (split at $h:ident <;> first | cases $h:ident | skip)))

theorem checkHazard_verified {finding payload : Json} {msg : String}
    (h : checkHazard finding payload = (.verified, msg)) :
    (∃ l : AIRLean.HazardRules.Launch,
      (l.grid = true ∧ l.limit < l.threads) ∨
      (∃ d, l.dynamic = some d ∧ l.tgLimit < l.static + d)) ∨
    (∃ u : AIRLean.HazardRules.Unwritten,
      u.hold = true ∧ u.sees = some true ∧ u.generated = false ∧
      u.saturated = false ∧ u.readerWrites = false ∧ u.clean = true) ∨
    (∃ (tr : AIRLean.CmdOrder.Trace) (g : AIRLean.HazardRules.CbError),
      AIRLean.CmdOrder.keysUniqueB tr = true ∧
      AIRLean.HazardRules.LaterUse tr g.cb ∧ g.domainOk = true ∧
      ∃ c, g.code = some c ∧ c ∈ AIRLean.HazardRules.programCodes) ∨
    (∃ (tr : AIRLean.CmdOrder.Trace) (mw : AIRLean.CmdOrder.Op → Nat → Bool)
       (cx : AIRLean.HazardRules.Ctx) (ws : List AIRLean.HazardRules.Byte)
       (a b : AIRLean.CmdOrder.Op) (uid : Nat) (v : AIRLean.CmdOrder.Verdict)
       (rel : AIRLean.HazardRules.Rel) (t : AIRLean.HazardRules.Tier),
      let ix := AIRLean.CmdOrder.index tr
      AIRLean.CmdOrder.trackedOk tr ix = true ∧
      AIRLean.CmdOrder.keysUniqueB tr = true ∧
      AIRLean.HazardRules.raceTier tr ix (AIRLean.CmdOrder.graph tr mw ix true)
        (AIRLean.CmdOrder.graph tr mw ix false) cx ws a b uid = .ok (v, rel, t) ∧
      (t = .definite ∨ t = .confirmed)) ∨
    (∃ (tr : AIRLean.CmdOrder.Trace) (cx : AIRLean.HazardRules.Ctx) (tp : AIRLean.HazardRules.Trap),
      AIRLean.CmdOrder.keysUniqueB tr = true ∧
      (∃ fword uid, parseHzFenceOps payload = .ok fword ∧ fword[tp.op.n]? ≠ some uid) ∧
      AIRLean.HazardRules.Racing tr tp ∧ AIRLean.HazardRules.Exact tp ∧
      ¬ AIRLean.HazardRules.EventSync tr tp.cb ∧ tr.mlx = [] ∧ cx.efault = false) := by
  unfold checkHazard at h; dsimp only at h
  generalize hzMode finding payload = mode at h
  split at h; · cases h
  · split at h
    · repeat' (first | (cases h; done) | split at h)
      rename_i l _ hd; simp only [Bool.or_eq_true, beq_iff_eq] at hd
      refine .inl ⟨l, ?_⟩
      rcases hd with hth | htg
      · exact .inl (AIRLean.HazardRules.Launch.threads_definite l (fun l => l.grid = true ∧ l.limit < l.threads) (fun _ hg hl => ⟨hg, hl⟩) hth)
      · exact .inr (AIRLean.HazardRules.Launch.tgmem_definite l (fun l => ∃ d, l.dynamic = some d ∧ l.tgLimit < l.static + d) (fun _ d hd hl => ⟨d, hd, hl⟩) htg)
    · repeat' (first | (cases h; done) | split at h)
      rename_i u _ hd; simp only [beq_iff_eq] at hd
      exact .inr (.inl ⟨u, AIRLean.HazardRules.unwritten_definite u hd⟩)
    · split at h; · cases h
      · rename_i hge; peel_except hge; simp only [Except.ok.injEq] at hge
        exact .inr (.inr (.inl ⟨_, _, by grind, AIRLean.HazardRules.gpu_error_confirmed _ _ hge⟩))
      · cases h
    · split at h; · cases h
      · rename_i v rel hrc; peel_except hrc
        exact .inr (.inr (.inr (.inl ⟨_, _, _, _, _, _, _, v, rel, .definite, by grind, by grind, hrc, .inl rfl⟩)))
      · rename_i v rel hrc; peel_except hrc
        exact .inr (.inr (.inr (.inl ⟨_, _, _, _, _, _, _, v, rel, .confirmed, by grind, by grind, hrc, .inr rfl⟩)))
      · cases h
    · split at h; · cases h
      · rename_i hho; peel_except hho
        -- Finish peeling the nested `natAt`/`optAt`/`boolAt` after `uid?` matching.
        (repeat' (split at hho <;> first | cases hho | skip))
        all_goals (
          simp only [Except.ok.injEq] at hho
          unfold AIRLean.HazardPairs.hostTierW at hho
          split at hho
          · cases hho
          · rename_i hfw
            exact .inr (.inr (.inr (.inr ⟨_, _, _, by grind, ⟨_, _, by assumption, by simpa using hfw⟩,
              AIRLean.HazardRules.host_definite _ _ _ hho⟩))))
      · cases h
    · cases h

private theorem ovfInnerFold_spec {p : AIRLean.Overflow.Prog}
    {r : AIRLean.Overflow.Result} {recorded : Bool} {cap : Int} {wantLine : Option Nat}
    {found : List AIRLean.Overflow.GuardedFinding}
    (hfound : ∀ gf ∈ found, AIRLean.Overflow.Found p gf.finding) :
    ∀ (init : Bool × Bool × Option Nat),
      let res := found.foldl (fun (wr, dw, dl) gf =>
        let fnd := gf.finding
        match r.accs.find? (·.info.id == fnd.id) with
        | some v =>
          if wantLine.isNone || wantLine == some v.info.line then
            let isDef := recorded && AIRLean.Overflow.definiteWrap cap v.info.size v.flags fnd gf.demandedReasons
            (true, dw || isDef, dl.orElse fun () => if isDef then some v.info.line else none)
          else (wr, dw, dl)
        | none => (wr, dw, dl)) init
      (res.1 = true → init.1 = true ∨ ∃ gf v, gf ∈ found ∧ AIRLean.Overflow.Found p gf.finding ∧
        v ∈ r.accs ∧ v.info.id = gf.finding.id ∧ (wantLine.isNone = true ∨ wantLine = some v.info.line)) ∧
      (res.2.1 = true → init.2.1 = true ∨ (recorded = true ∧ ∃ gf v, gf ∈ found ∧
        AIRLean.Overflow.Found p gf.finding ∧ v ∈ r.accs ∧ v.info.id = gf.finding.id ∧
        (wantLine.isNone = true ∨ wantLine = some v.info.line) ∧
        AIRLean.Overflow.definiteWrap cap v.info.size v.flags gf.finding gf.demandedReasons = true ∧
        gf.demandedReasons = [])) := by
  induction found with
  | nil => intro init; exact ⟨.inl, .inl⟩
  | cons gf rest ih =>
    intro init; dsimp only [List.foldl_cons]
    have hf := hfound gf (.head _)
    have hrest : ∀ g ∈ rest, AIRLean.Overflow.Found p g.finding := fun g hm => hfound g (.tail _ hm)
    cases hfind : r.accs.find? (·.info.id == gf.finding.id) with
    | none =>
      obtain ⟨h1, h2⟩ := ih hrest init
      exact ⟨fun ht => (h1 ht).imp id fun ⟨g, v, hm, hfp, hv, hid, hl⟩ => ⟨g, v, .tail _ hm, hfp, hv, hid, hl⟩,
             fun ht => (h2 ht).imp id fun ⟨hr, g, v, hm, hfp, hv, hid, hl, hd, hgr⟩ => ⟨hr, g, v, .tail _ hm, hfp, hv, hid, hl, hd, hgr⟩⟩
    | some v =>
      have ⟨hvmem, hvid⟩ : v ∈ r.accs ∧ v.info.id = gf.finding.id := by
        have := Array.find?_eq_some_iff_append.mp hfind
        obtain ⟨hp, as, bs, hEq, _⟩ := this
        refine ⟨?_, beq_iff_eq.mp hp⟩
        rw [← Array.mem_toList_iff, hEq]; simp
      by_cases hln : (wantLine.isNone || wantLine == some v.info.line) = true
      · simp only [hln, ↓reduceIte]
        have hln' : wantLine.isNone = true ∨ wantLine = some v.info.line := by
          simpa [Bool.or_eq_true, beq_iff_eq] using hln
        obtain ⟨h1, h2⟩ := ih hrest (true, init.2.1 || (recorded && AIRLean.Overflow.definiteWrap cap v.info.size v.flags gf.finding gf.demandedReasons),
          init.2.2.orElse fun () => if (recorded && AIRLean.Overflow.definiteWrap cap v.info.size v.flags gf.finding gf.demandedReasons) = true then some v.info.line else none)
        constructor
        · intro _; exact .inr ⟨gf, v, .head _, hf, hvmem, hvid, hln'⟩
        · intro ht
          rcases h2 ht with hinit | ⟨hr, g, v', hm, hfp, hv', hid', hl', hd', hgr'⟩
          · simp only [Bool.or_eq_true, Bool.and_eq_true] at hinit
            rcases hinit with h0 | ⟨hr, hd⟩
            · exact .inl h0
            · have hgr : gf.demandedReasons = [] := by
                simp only [AIRLean.Overflow.definiteWrap, Bool.and_eq_true, List.isEmpty_iff] at hd; exact hd.2
              exact .inr ⟨hr, gf, v, .head _, hf, hvmem, hvid, hln', hd, hgr⟩
          · exact .inr ⟨hr, g, v', .tail _ hm, hfp, hv', hid', hl', hd', hgr'⟩
      · simp only [hln, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨h1, h2⟩ := ih hrest init
        exact ⟨fun ht => (h1 ht).imp id fun ⟨g, v', hm, hfp, hv', hid', hl'⟩ => ⟨g, v', .tail _ hm, hfp, hv', hid', hl'⟩,
               fun ht => (h2 ht).imp id fun ⟨hr, g, v', hm, hfp, hv', hid', hl', hd', hgr'⟩ => ⟨hr, g, v', .tail _ hm, hfp, hv', hid', hl', hd', hgr'⟩⟩

private theorem ovfOuterFold_sound {p : AIRLean.Overflow.Prog}
    {r : AIRLean.Overflow.Result} {data : Nat → Bool}
    {guards : Array AIRLean.Overflow.DemandedSite}
    {accSlices : Std.HashMap Nat (Std.HashSet Nat)}
    {recorded : Bool} {cap : Int} {fuel : Nat} {wantLine : Option Nat}
    (pickOf : Std.HashMap String Int → Nat → Int)
    (ws : List (Std.HashMap String Int)) :
    ∀ (init : Bool × Bool × Option Nat),
      let res := ws.foldl (fun (acc : Bool × Bool × Option Nat) w =>
        let (found, _) := AIRLean.Overflow.runGuarded p (pickOf w) data guards accSlices fuel p.init
          (Array.replicate p.nregs false) #[]
        found.foldl (fun (wr, dw, dl) gf =>
          let fnd := gf.finding
          match r.accs.find? (·.info.id == fnd.id) with
          | some v =>
            if wantLine.isNone || wantLine == some v.info.line then
              let isDef := recorded && AIRLean.Overflow.definiteWrap cap v.info.size v.flags fnd gf.demandedReasons
              (true, dw || isDef, dl.orElse fun () => if isDef then some v.info.line else none)
            else (wr, dw, dl)
          | none => (wr, dw, dl)) acc) init
      (res.1 = true → init.1 = true ∨
        ∃ pick gf v,
          gf ∈ (AIRLean.Overflow.runGuarded p pick data guards accSlices fuel p.init (Array.replicate p.nregs false) #[]).1 ∧
          AIRLean.Overflow.Found p gf.finding ∧ v ∈ r.accs ∧ v.info.id = gf.finding.id ∧
          (wantLine.isNone = true ∨ wantLine = some v.info.line)) ∧
      (res.2.1 = true → init.2.1 = true ∨
        (recorded = true ∧ ∃ pick gf v,
          gf ∈ (AIRLean.Overflow.runGuarded p pick data guards accSlices fuel p.init (Array.replicate p.nregs false) #[]).1 ∧
          AIRLean.Overflow.Found p gf.finding ∧ v ∈ r.accs ∧ v.info.id = gf.finding.id ∧
          (wantLine.isNone = true ∨ wantLine = some v.info.line) ∧
          AIRLean.Overflow.definiteWrap cap v.info.size v.flags gf.finding gf.demandedReasons = true ∧
          gf.demandedReasons = [])) := by
  induction ws with
  | nil => intro init; exact ⟨.inl, .inl⟩
  | cons w rest ih =>
    intro init; dsimp only [List.foldl_cons]
    let found := (AIRLean.Overflow.runGuarded p (pickOf w) data guards accSlices fuel p.init (Array.replicate p.nregs false) #[]).1
    have hfound : ∀ gf ∈ found.toList, AIRLean.Overflow.Found p gf.finding := fun gf hm => by
      have hmap := AIRLean.Overflow.runGuarded_findings_eq p (pickOf w) data guards accSlices fuel p.init (Array.replicate p.nregs false) #[]
      simp only [Array.map_empty] at hmap
      have hmem : gf.finding ∈ (AIRLean.Overflow.run p (pickOf w) data fuel p.init (Array.replicate p.nregs false) #[]).1 := by
        rw [← hmap]; exact Array.mem_map.mpr ⟨gf, Array.mem_toList_iff.mp hm, rfl⟩
      exact AIRLean.Overflow.run_sound p (pickOf w) data fuel p.init (Array.replicate p.nregs false) #[]
        .init (fun _ he => by simp at he) gf.finding hmem
    let mid := found.toList.foldl (fun (wr, dw, dl) gf =>
      let fnd := gf.finding
      match r.accs.find? (·.info.id == fnd.id) with
      | some v =>
        if wantLine.isNone || wantLine == some v.info.line then
          let isDef := recorded && AIRLean.Overflow.definiteWrap cap v.info.size v.flags fnd gf.demandedReasons
          (true, dw || isDef, dl.orElse fun () => if isDef then some v.info.line else none)
        else (wr, dw, dl)
      | none => (wr, dw, dl)) init
    have hmid_eq : found.foldl (fun (wr, dw, dl) gf =>
      let fnd := gf.finding
      match r.accs.find? (·.info.id == fnd.id) with
      | some v =>
        if wantLine.isNone || wantLine == some v.info.line then
          let isDef := recorded && AIRLean.Overflow.definiteWrap cap v.info.size v.flags fnd gf.demandedReasons
          (true, dw || isDef, dl.orElse fun () => if isDef then some v.info.line else none)
        else (wr, dw, dl)
      | none => (wr, dw, dl)) init = mid := by rw [← Array.foldl_toList]
    have ⟨hm1, hm2⟩ := ovfInnerFold_spec (p := p) (r := r) (recorded := recorded) (cap := cap) (wantLine := wantLine) hfound init
    have ⟨ht1, ht2⟩ := ih mid
    rw [hmid_eq]
    constructor
    · intro h1
      rcases ht1 h1 with hmid' | htail
      · rcases hm1 hmid' with h0 | ⟨gf, v, hfm, hfp, hv, hid, hl⟩
        · exact .inl h0
        · exact .inr ⟨pickOf w, gf, v, Array.mem_toList_iff.mp hfm, hfp, hv, hid, hl⟩
      · exact .inr htail
    · intro h2
      rcases ht2 h2 with hmid' | htail
      · rcases hm2 hmid' with h0 | ⟨hr, gf, v, hfm, hfp, hv, hid, hl, hd, hgr⟩
        · exact .inl h0
        · exact .inr ⟨hr, pickOf w, gf, v, Array.mem_toList_iff.mp hfm, hfp, hv, hid, hl, hd, hgr⟩
      · exact .inr htail

private theorem ovfOuterFold_eq_sound {p : AIRLean.Overflow.Prog}
    {r : AIRLean.Overflow.Result} {data : Nat → Bool}
    {guards : Array AIRLean.Overflow.DemandedSite}
    {accSlices : Std.HashMap Nat (Std.HashSet Nat)}
    {recorded : Bool} {cap : Int} {fuel : Nat} {wantLine : Option Nat}
    {pickOf : Std.HashMap String Int → Nat → Int}
    {ws : List (Std.HashMap String Int)} {init res : Bool × Bool × Option Nat}
    (hres : ws.foldl (fun (acc : Bool × Bool × Option Nat) w =>
      let (found, _) := AIRLean.Overflow.runGuarded p (pickOf w) data guards accSlices fuel p.init
        (Array.replicate p.nregs false) #[]
      found.foldl (fun (wr, dw, dl) gf =>
        let fnd := gf.finding
        match r.accs.find? (·.info.id == fnd.id) with
        | some v =>
          if wantLine.isNone || wantLine == some v.info.line then
            let isDef := recorded && AIRLean.Overflow.definiteWrap cap v.info.size v.flags fnd gf.demandedReasons
            (true, dw || isDef, dl.orElse fun () => if isDef then some v.info.line else none)
          else (wr, dw, dl)
        | none => (wr, dw, dl)) acc) init = res) :
    (res.1 = true → init.1 = true ∨
      ∃ pick gf v,
        gf ∈ (AIRLean.Overflow.runGuarded p pick data guards accSlices fuel p.init (Array.replicate p.nregs false) #[]).1 ∧
        AIRLean.Overflow.Found p gf.finding ∧ v ∈ r.accs ∧ v.info.id = gf.finding.id ∧
        (wantLine.isNone = true ∨ wantLine = some v.info.line)) ∧
    (res.2.1 = true → init.2.1 = true ∨
      (recorded = true ∧ ∃ pick gf v,
        gf ∈ (AIRLean.Overflow.runGuarded p pick data guards accSlices fuel p.init (Array.replicate p.nregs false) #[]).1 ∧
        AIRLean.Overflow.Found p gf.finding ∧ v ∈ r.accs ∧ v.info.id = gf.finding.id ∧
        (wantLine.isNone = true ∨ wantLine = some v.info.line) ∧
        AIRLean.Overflow.definiteWrap cap v.info.size v.flags gf.finding gf.demandedReasons = true ∧
        gf.demandedReasons = [])) := by
  subst hres; exact ovfOuterFold_sound pickOf ws init

theorem checkOverflowPure_verified {airBytes : ByteArray} {cert finding payload : Json} {msg : String}
    (h : checkOverflowPure airBytes cert finding payload = (.verified, msg)) :
    (∃ want, field? cert "air_sha256" = some (.str want) ∧ Sha256.hex (Sha256.hash airBytes) = want) ∧
    (∃ mod, AIRLean.IR.Parse.parseModule airBytes = .ok mod ∧
      ∃ ctx l, AIRLean.Overflow.lowerKernel (AIRLean.Overflow.inlineCalls mod (strOf payload "kernel")) (strOf payload "kernel") ctx = .ok l ∧
        ∃ pick data gf v,
          gf ∈ (AIRLean.Overflow.runGuarded l.prog pick data l.demandedGuards (AIRLean.Overflow.accSliceRegs l)
            (jInt payload "fuel" 300000).toNat l.prog.init (Array.replicate l.prog.nregs false) #[]).1 ∧
          AIRLean.Overflow.Found l.prog gf.finding ∧
          v ∈ (AIRLean.Overflow.verdicts l).accs ∧ v.info.id = gf.finding.id ∧
          ((jNat? finding "line").isNone = true ∨ jNat? finding "line" = some v.info.line) ∧
          ((boolOf payload "recorded" false = true ∧
            AIRLean.Overflow.definiteWrap (min (jInt payload "cap" (2 ^ 36)) (2 ^ 36)) v.info.size v.flags gf.finding gf.demandedReasons = true ∧
            gf.demandedReasons = []) ∨
           boolOf payload "recorded" false = false)) := by
  unfold checkOverflowPure evalOverflowPure at h
  split at h
  · rename_i want hsha; split at h
    · cases h
    · rename_i hne; simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hne; dsimp only at h
      split at h; · cases h
      split at h; · cases h
      split at h; · cases h
      rename_i mod hmod
      split at h; · cases h
      rename_i tptg tgpg tpg hdims
      split at h; · cases h
      rename_i l hl
      refine ⟨⟨want, hsha, hne⟩, ⟨mod, hmod, _, l, hl, ?_⟩⟩
      let dataFn : Nat → Bool := fun d => (l.data.foldl (fun (a : Array Bool) d => a.setIfInBounds d true)
        (Array.replicate l.prog.nregs false)).getD d false
      generalize hres : ovfEvalWitnessesWithLine l (AIRLean.Overflow.verdicts l) dataFn
        (boolOf payload "recorded" false) (min (jInt payload "cap" (2 ^ 36)) (2 ^ 36))
        (jInt payload "fuel" 300000).toNat (jNat? finding "line") _ = res at h
      rcases res with ⟨wrapped, defWrap, defLine⟩
      unfold ovfEvalWitnessesWithLine at hres
      have hspec := ovfOuterFold_eq_sound (p := l.prog) (r := AIRLean.Overflow.verdicts l)
        (data := dataFn) (guards := l.demandedGuards) (accSlices := AIRLean.Overflow.accSliceRegs l)
        (recorded := boolOf payload "recorded" false)
        (cap := min (jInt payload "cap" (2 ^ 36)) (2 ^ 36)) (fuel := (jInt payload "fuel" 300000).toNat)
        (wantLine := jNat? finding "line") hres
      by_cases hd : defWrap = true
      · rcases hspec.2 hd with hfalse | ⟨hr, pick, gf, v, hfm, hfp, hv, hid, hln, hdef, hgr⟩
        · cases hfalse
        · exact ⟨pick, dataFn, gf, v, hfm, hfp, hv, hid, hln, .inl ⟨hr, hdef, hgr⟩⟩
      · simp only [hd, ↓reduceIte] at h
        by_cases hnw : (!boolOf payload "recorded" false && wrapped) = true
        · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnw
          rcases hspec.1 hnw.2 with hfalse | ⟨pick, gf, v, hfm, hfp, hv, hid, hln⟩
          · cases hfalse
          · exact ⟨pick, dataFn, gf, v, hfm, hfp, hv, hid, hln, .inr hnw.1⟩
        · simp only [hnw, ↓reduceIte] at h; cases h
  · cases h

theorem checkWithSealGuard_some {label : String} {finding : Json} {expSrc? : Option String}
    {expKind : String} {expTier? : Option String} {reqK : String} {checkKernel : Bool}
    {run : Unit → Outcome} {mkSeal : Unit → AIRLean.Verdict.Seal.Record} {rec : AIRLean.Verdict.Seal.Record}
    (h : (checkWithSealGuard label finding expSrc? expKind expTier? reqK checkKernel run mkSeal).2 = some rec) :
    (run ()).1 = .verified ∧ rec = mkSeal () := by
  unfold checkWithSealGuard at h; dsimp only at h
  repeat' (first | (cases h; done) | split at h)
  rename_i hok; simp only [Option.some.injEq] at h
  exact ⟨by cases hst : (run ()).1 <;> rw [hst] at hok <;> first | rfl | exact absurd hok (by decide), h.symm⟩

theorem checkFuzzWithSeal_sound {finding payload : Json} {msg : String} {rec : AIRLean.Verdict.Seal.Record}
    (h : checkFuzzWithSeal finding payload = ((.verified, msg), some rec)) :
    rec.decider = "fuzzcheck" ∧ rec.source = "fuzz" ∧ rec.kind = "numeric" ∧
    rec.tier = AIRLean.Verdict.Seal.CONFIRMED ∧
    rec.kernel = fuzzReqKernel payload ∧ rec.rule = "fuzz" ∧
    ∃ req id rest, field? payload "request" = some (.str req) ∧
      (AIRLean.Fuzz.answerAll req).splitOn " " = id :: "confirmed" :: rest := by
  unfold checkFuzzWithSeal at h; dsimp only at h
  split at h
  · simp only [Prod.mk.injEq] at h; cases h.2
  · obtain ⟨_, rfl⟩ := checkWithSealGuard_some (congrArg Prod.snd h)
    unfold checkWithSealGuard at h; dsimp only at h
    repeat' (first
      | (simp only [Prod.mk.injEq, Option.some.injEq] at h
         exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, checkFuzz_verified h.1⟩)
      | (simp only [Prod.mk.injEq, Option.some.injEq] at h; cases h.1; done)
      | (simp only [Prod.mk.injEq] at h; cases h.2; done)
      | split at h)

end AIRLean.Rec.DeciderCert

namespace AIRLean.Rec.ReaderProof
open Lean AIRLean.Rec

/-! ## 4. `Rec.Cert` and `Rec.DeciderCert` soundness & tier-bound invariants -/

/-- `checkOverflowPureWithSeal` never verifies or mints a `DEFINITE` seal when `payload.recorded`
is false. -/
theorem checkOverflowPureWithSeal_rejects_unrecorded
    {airBytes : ByteArray} {cert finding payload : Json}
    (hrec : DeciderCert.boolOf payload "recorded" false = false) :
    (DeciderCert.checkOverflowPureWithSeal airBytes cert finding payload).1.1 ≠ .verified ∧
    (DeciderCert.checkOverflowPureWithSeal airBytes cert finding payload).2 = none := by
  unfold DeciderCert.checkOverflowPureWithSeal; dsimp only
  (repeat' split) <;> simp_all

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
      ∃ ctx l, AIRLean.Overflow.lowerKernel (AIRLean.Overflow.inlineCalls mod (DeciderCert.strOf payload "kernel")) (DeciderCert.strOf payload "kernel") ctx = .ok l) := by
  unfold DeciderCert.checkOverflowPureWithSeal at h; dsimp only at h
  (repeat' (first | (simp only [Prod.mk.injEq] at h; cases h.2; done) | split at h)) <;>
    (rename_i hrec _ _
     have hrecT : DeciderCert.boolOf payload "recorded" false = true := by
       cases hb : DeciderCert.boolOf payload "recorded" false <;> simp_all
     simp only [Prod.mk.injEq, Option.some.injEq] at h
     rcases h with ⟨hev, rfl⟩
     have hcp : DeciderCert.checkOverflowPure airBytes cert finding payload = (.verified, msg) := by
       unfold DeciderCert.checkOverflowPure; exact hev
     obtain ⟨hsha, mod, hmod, ctx, l, hl, _⟩ := DeciderCert.checkOverflowPure_verified hcp
     exact ⟨hrecT, rfl, rfl, rfl, hsha, mod, hmod, ctx, l, hl⟩)

/-- `checkFuzzWithSeal` is strictly `CONFIRMED`-only: any emitted seal has `tier = CONFIRMED`
and never `DEFINITE`. -/
theorem checkFuzzWithSeal_never_definite {finding payload : Json}
    {rec : AIRLean.Verdict.Seal.Record}
    (h : (DeciderCert.checkFuzzWithSeal finding payload).2 = some rec) :
    rec.tier = AIRLean.Verdict.Seal.CONFIRMED ∧ rec.tier ≠ AIRLean.Verdict.Seal.DEFINITE := by
  unfold DeciderCert.checkFuzzWithSeal at h; dsimp only at h
  split at h
  · cases h
  · obtain ⟨_, rfl⟩ := DeciderCert.checkWithSealGuard_some h
    exact ⟨rfl, show AIRLean.Verdict.Seal.CONFIRMED ≠ AIRLean.Verdict.Seal.DEFINITE by decide⟩

/-- `checkObservedWithSeal` on `"observed"` (or absent `op`) is strictly `CONFIRMED`-only and
never emits a `DEFINITE` seal. -/
theorem checkObservedWithSeal_observed_never_definite {finding payload : Json}
    {rec : AIRLean.Verdict.Seal.Record}
    (hop : DeciderCert.field? payload "op" = none ∨ DeciderCert.field? payload "op" = some (.str "observed"))
    (h : (DeciderCert.checkObservedWithSeal finding payload).2 = some rec) :
    rec.tier = AIRLean.Verdict.Seal.CONFIRMED ∧ rec.tier ≠ AIRLean.Verdict.Seal.DEFINITE := by
  unfold DeciderCert.checkObservedWithSeal at h; unfold DeciderCert.field? at hop; dsimp only at h
  rcases hop with hop | hop <;> simp only [AIRLean.JsonUtil.jStr?, hop, Option.bind_none, Option.bind_some,
    AIRLean.JsonUtil.asStr?, Option.getD_none, Option.getD_some] at h <;>
    ((repeat' (first | (cases h; done) | split at h)) <;>
      (simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, show AIRLean.Verdict.Seal.CONFIRMED ≠ AIRLean.Verdict.Seal.DEFINITE by decide⟩))

theorem checkObservedWithSeal_guard_no_seal {finding payload : Json}
    (hop : DeciderCert.field? payload "op" = some (.str "guard")) :
    (DeciderCert.checkObservedWithSeal finding payload).2 = none := by
  unfold DeciderCert.checkObservedWithSeal; unfold DeciderCert.field? at hop
  simp [AIRLean.JsonUtil.jStr?, AIRLean.JsonUtil.asStr?, hop]

theorem checkHazardWithSeal_gpuError_never_definite {finding payload : Json}
    {rec : AIRLean.Verdict.Seal.Record}
    (hmode : DeciderCert.field? payload "kind" = some (.str "gpu_error"))
    (h : (DeciderCert.checkHazardWithSeal finding payload).2 = some rec) :
    rec.tier = AIRLean.Verdict.Seal.CONFIRMED ∧ rec.tier ≠ AIRLean.Verdict.Seal.DEFINITE := by
  unfold DeciderCert.checkHazardWithSeal DeciderCert.hzMode DeciderCert.hzSealSpec at h
  unfold DeciderCert.field? at hmode; dsimp only at h
  simp only [hmode] at h
  split at h
  · cases h
  · split at h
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
  have allPos {xs : Array Nat} (ha : xs.all (· > 0) = true) : ∀ x ∈ xs.toList, x > 0 := fun x hx => by
    simpa using Array.all_eq_true_iff_forall_mem.mp ha x (Array.mem_toList_iff.mp hx)
  obtain ⟨i, hi, hge⟩ := Array.any_eq_true.mp hwrap
  obtain ⟨j, hj, hpi⟩ := Array.any_eq_true.mp hloses
  simp only [Bool.and_eq_true, decide_eq_true_eq, h1shl] at hge hpi
  refine ⟨by grind, hpos.1.1.1, hpos.1.1.2, allPos hpos.1.2, allPos hpos.2,
    ⟨(Cert.pad3 d.threadsPerGrid)[i], Array.mem_toList_iff.mpr (Array.getElem_mem hi), hge⟩,
    ⟨((Cert.pad3 d.threadsPerGrid).zip (Cert.pad3 d.tpt))[j],
      Array.mem_toList_iff.mpr (Array.getElem_mem hj), hpi⟩⟩

end AIRLean.Rec.ReaderProof

namespace AIRLean.Rec

theorem unshuffle4_shuffle4 (bs : ByteArray) : unshuffle4 (shuffle4 bs) = bs := by
  cases bs with
  | mk data =>
    unfold unshuffle4 shuffle4; dsimp only
    have hsz : (permutePlanes data 4 (data.size / 4) (Nat.mul_div_le _ 4)).size = data.size :=
      ReaderProof.permutePlanes_size ..
    congr 1; simp only [ByteArray.size, hsz]
    exact ReaderProof.permutePlanes_inv data 4 (data.size / 4) (Nat.mul_div_le _ 4) _

theorem unshuffle2_shuffle2 (bs : ByteArray) : unshuffle2 (shuffle2 bs) = bs := by
  cases bs with
  | mk data =>
    unfold unshuffle2 shuffle2; dsimp only
    have hsz : (permutePlanes data 2 (data.size / 2) (Nat.mul_div_le _ 2)).size = data.size :=
      ReaderProof.permutePlanes_size ..
    congr 1; simp only [ByteArray.size, hsz]
    exact ReaderProof.permutePlanes_inv data 2 (data.size / 2) (Nat.mul_div_le _ 2) _

private theorem missingSeqRunsAux_valid (seen : List Nat) (nxt : Option Nat) (acc : List (Nat × Nat))
    (hacc : ∀ p ∈ acc, p.1 ≤ p.2) : ∀ p ∈ missingSeqRunsAux seen nxt acc, p.1 ≤ p.2 := by
  induction seen generalizing nxt acc with
  | nil => intro p hp; exact hacc p (List.mem_reverse.mp hp)
  | cons v vs ih =>
    apply ih; intro p hp; cases nxt with
    | none => exact hacc p hp
    | some x =>
      dsimp only at hp
      by_cases hvx : v > x
      · simp only [hvx, ↓reduceIte] at hp; rcases List.mem_cons.mp hp with rfl | hp' <;> first | omega | exact hacc p hp'
      · simp only [hvx, ↓reduceIte] at hp; exact hacc p hp

theorem missingSeqRuns_valid (seen : List Nat) (lo hi : Option Nat) :
    ∀ p ∈ missingSeqRuns seen lo hi, p.1 ≤ p.2 := by
  unfold missingSeqRuns
  have hbase := missingSeqRunsAux_valid seen lo [] (fun _ h => nomatch h)
  cases hi with
  | none => exact hbase
  | some h =>
    dsimp only; cases seen.getLast? <;> cases lo <;> dsimp only
    · exact hbase
    all_goals
      split
      · intro p hp; rcases List.mem_append.mp hp with hp1 | hp2
        · exact hbase p hp1
        · simp only [List.mem_singleton] at hp2; subst hp2; omega
      · exact hbase

end AIRLean.Rec

namespace AIRLean.Rec.Cert
open Lean

theorem inputBindingOk_sound {v2 : Bool} {x : Json} {b : Binding}
    (h : inputBindingOk v2 x b = true) :
    (get? x "index").bind intOf = some b.index ∧
    get? x "buffer_id" = some (.str b.bufferId) ∧
    (v2 = true → (get? x "length").bind natOf = some b.length) := by
  unfold inputBindingOk at h; split at h
  · rename_i idx bid hidx hbid
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true'] at h
    rcases h with ⟨⟨rfl, rfl⟩, hlen⟩
    exact ⟨hidx, hbid, fun hv2 => hlen.resolve_left (by simp [hv2])⟩
  · cases h

theorem tierFieldOk_v2_sound {f : Json} (h : tierFieldOk true f = true) :
    get? f "tier" = some (.str DEFINITE) ∨ get? f "tier" = some (.str CONFIRMED) := by
  unfold tierFieldOk at h; split at h
  · rename_i t ht; rcases Bool.or_eq_true_iff.mp h with h1 | h2 <;>
      simp [beq_iff_eq.mp (by first | exact h1 | exact h2), ht]
  · cases h
  · cases h

theorem metallibBitcodeRequiredOk_v2_sound {cert : Json}
    (h : metallibBitcodeRequiredOk true "metallib" cert = true) :
    ∃ s, get? cert "bitcode_sha256" = some (.str s) ∧ s.isEmpty = false := by
  unfold metallibBitcodeRequiredOk at h; simp only [Bool.true_and, beq_self_eq_true, ↓reduceIte] at h
  split at h
  · rename_i s hs; exact ⟨s, hs, by simpa using h⟩
  · cases h

theorem metallibBitcodeRequiredOk_v2_missing {cert : Json}
    (h : get? cert "bitcode_sha256" = none) :
    metallibBitcodeRequiredOk true "metallib" cert = false := by
  simp [metallibBitcodeRequiredOk, h]

theorem extentEntryDiffer_v2_missing {x : Json} {b : Binding}
    (hb : b.extent.isSome = true) (hx : get? x "extent" = none) :
    (extentEntryDiffer true x b).isSome = true := by
  unfold extentEntryDiffer; simp [hx, hb]

end AIRLean.Rec.Cert
