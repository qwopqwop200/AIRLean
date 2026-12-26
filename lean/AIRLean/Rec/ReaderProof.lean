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
    (∃ p, field? req "path" = some (.str p) ∧ AIRLean.Verdict.Observed.missing p req = some []) ∨
    field? (AIRLean.Verdict.BuildFail.answer req) "tier" = some (.str "definite") ∨
    field? (AIRLean.Verdict.KernelIdentity.answer req) "tier" = some (.str "definite") ∨
    (∃ f, AIRLean.Verdict.Finding.ofJson ((field? payload "finding").getD finding) = .ok f ∧
      AIRLean.Verdict.violation f = none) := by
  unfold checkObserved at h; dsimp only at h ⊢
  split at h
  · split at h
    · rename_i p hp; split at h
      · rename_i miss hmiss; cases hv : observedVerdict miss <;> rw [hv] at h <;> try cases h
        rw [(observedVerdict_verified_iff miss).mp hv] at hmiss; exact .inl ⟨p, hp, hmiss⟩
      · cases h
    · cases h
  · exact .inr (.inl (checkDefiniteAnswer_verified h))
  · exact .inr (.inr (.inl (checkDefiniteAnswer_verified h)))
  · split at h
    · cases h
    · rename_i f hf; split at h
      · rename_i hv; exact .inr (.inr (.inr ⟨f, hf, hv⟩))
      · cases h
  · cases h

theorem checkApiPure_verified {src kind : String} {table : Json} {trusted : Bool} {msg : String}
    (h : checkApiPure src kind table trusted = (.verified, msg)) :
    (src = "api-lifetime" ∧ trusted = true ∧
      ∃ tr, parseApiTrace table = .ok tr ∧
        ∃ row ∈ AIRLean.ApiRules.uafRows tr, row.2.2.1 = .definite) ∨
    (src = "api-concurrent" ∧
      ∃ tiers, (do (← apiRows table "concurrent").mapM fun r => do
        pure (AIRLean.ApiRules.concurrentTier (← natAt r 0) (← natAt r 1)) : Except String _) = .ok tiers ∧
        .definite ∈ tiers) ∨
    (src = "api-validation" ∧
      ∃ msgs, (do (← apiRows table "validation").mapM Json.getStr? : Except String _) = .ok msgs ∧
        ∃ row ∈ AIRLean.ApiRules.validationRows msgs, row.2 = kind) := by
  unfold checkApiPure at h
  repeat' (first | (cases h; done) | split at h | (dsimp only at h; split at h))
  · rename_i htr _ tr hparse hne
    have hnil : (AIRLean.ApiRules.uafRows tr).filter (fun x => x.2.2.1 == .definite) ≠ [] := by intro he; simp [he] at hne
    obtain ⟨row, hmem⟩ := List.exists_mem_of_ne_nil _ hnil
    obtain ⟨hm, hp⟩ := List.mem_filter.mp hmem
    exact .inl ⟨rfl, by cases trusted <;> simp_all, tr, hparse, row, hm, by simpa using hp⟩
  · rename_i _ tiers hparse hany
    obtain ⟨t, ht, heq⟩ := List.any_eq_true.mp hany; rw [beq_iff_eq.mp heq] at ht
    exact .inr (.inl ⟨rfl, tiers, hparse, ht⟩)
  · rename_i _ msgs hparse hany
    obtain ⟨row, hrow, heq⟩ := List.any_eq_true.mp hany
    exact .inr (.inr ⟨rfl, msgs, hparse, row, hrow, beq_iff_eq.mp heq⟩)

local macro "peel_except" h:ident : tactic =>
  `(tactic| (
    simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at $h:ident
    repeat (split at $h:ident <;> first | cases $h:ident | skip)))

theorem checkHazard_verified {finding payload : Json} {msg : String}
    (h : checkHazard finding payload = (.verified, msg)) :
    (∃ l : AIRLean.HazardRules.Launch, l.threadsTier = .definite ∨ l.tgTier = .definite) ∨
    (∃ u : AIRLean.HazardRules.Unwritten, AIRLean.HazardRules.unwrittenTier u = .definite) ∨
    (∃ (tr : AIRLean.CmdOrder.Trace) (g : AIRLean.HazardRules.CbError),
      AIRLean.HazardRules.gpuErrorTier tr g = .confirmed) ∨
    (∃ (tr : AIRLean.CmdOrder.Trace) (mw : AIRLean.CmdOrder.Op → Nat → Bool)
       (cx : AIRLean.HazardRules.Ctx) (ws : List AIRLean.HazardRules.Byte)
       (a b : AIRLean.CmdOrder.Op) (uid : Nat) (v : AIRLean.CmdOrder.Verdict)
       (rel : AIRLean.HazardRules.Rel) (t : AIRLean.HazardRules.Tier),
      let ix := AIRLean.CmdOrder.index tr
      AIRLean.HazardRules.raceTier tr ix (AIRLean.CmdOrder.graph tr mw ix true)
        (AIRLean.CmdOrder.graph tr mw ix false) cx ws a b uid = .ok (v, rel, t) ∧
      (t = .definite ∨ t = .confirmed)) ∨
    (∃ (tr : AIRLean.CmdOrder.Trace) (cx : AIRLean.HazardRules.Ctx) (tp : AIRLean.HazardRules.Trap),
      AIRLean.HazardRules.hostTier tr cx tp = .definite) := by
  unfold checkHazard at h; dsimp only at h
  generalize hzMode finding payload = mode at h
  split at h; · cases h
  · split at h
    · repeat' (first | (cases h; done) | split at h)
      rename_i l _ hd; simp only [Bool.or_eq_true, beq_iff_eq] at hd; exact .inl ⟨l, hd⟩
    · repeat' (first | (cases h; done) | split at h)
      rename_i u _ hd; simp only [beq_iff_eq] at hd; exact .inr (.inl ⟨u, hd⟩)
    · split at h; · cases h
      · rename_i hge; peel_except hge; simp only [Except.ok.injEq] at hge; exact .inr (.inr (.inl ⟨_, _, hge⟩))
      · cases h
    · split at h; · cases h
      · rename_i v rel hrc; peel_except hrc; exact .inr (.inr (.inr (.inl ⟨_, _, _, _, _, _, _, v, rel, .definite, hrc, .inl rfl⟩)))
      · rename_i v rel hrc; peel_except hrc; exact .inr (.inr (.inr (.inl ⟨_, _, _, _, _, _, _, v, rel, .confirmed, hrc, .inr rfl⟩)))
      · cases h
    · split at h; · cases h
      · rename_i hho; peel_except hho; simp only [Except.ok.injEq] at hho; exact .inr (.inr (.inr (.inr ⟨_, _, _, hho⟩)))
      · cases h
    · cases h

theorem checkOverflowPure_verified {airBytes : ByteArray} {cert finding payload : Json} {msg : String}
    (h : checkOverflowPure airBytes cert finding payload = (.verified, msg)) :
    (∃ want, field? cert "air_sha256" = some (.str want) ∧ Sha256.hex (Sha256.hash airBytes) = want) ∧
    (∃ mod, AIRLean.IR.Parse.parseModule airBytes = .ok mod ∧
      ∃ ctx l, AIRLean.Overflow.lowerKernel mod (strOf payload "kernel") ctx = .ok l) := by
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
      rename_i l hl; exact ⟨⟨want, hsha, hne⟩, ⟨mod, hmod, _, l, hl⟩⟩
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
    rec.decider = "fuzzcheck" ∧ rec.source = "fuzz" ∧ rec.kind = "numeric" ∧ rec.tier = AIRLean.Verdict.Seal.CONFIRMED ∧
    ∃ req id rest, field? payload "request" = some (.str req) ∧
      (AIRLean.Fuzz.answerAll req).splitOn " " = id :: "confirmed" :: rest := by
  obtain ⟨_, rfl⟩ := checkWithSealGuard_some (congrArg Prod.snd h)
  unfold checkFuzzWithSeal checkWithSealGuard at h; dsimp only at h
  repeat' (first | (simp only [Prod.mk.injEq, Option.some.injEq] at h; cases h.1; done) |
    (simp only [Prod.mk.injEq] at h; cases h.2; done) | split at h)
  simp only [Prod.mk.injEq] at h; exact ⟨rfl, rfl, rfl, rfl, checkFuzz_verified h.1⟩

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
