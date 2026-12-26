import AIRLean.Rec.Recording

/-!
# Extents of `mx.fast.metal_kernel` arrays, checked

Checks and proves soundness (`rows_sound`) of `"kernel-arg"` buffer extents attached from pyhook
call marks (`Meta.calls`).
-/

namespace AIRLean.KernelExtent
open AIRLean.Rec

def candidates (cs : Array Calls) (d : Dispatch) : List (Option Sizes) :=
  cs.toList.filterMap fun c =>
    if c.name.any (!ofKernel d.kernel ·) then none else
    let k := (c.seqs.filter (· ≤ d.seq)).size
    if 0 < k && c.grid.all (· == d.grid) then some c.agreed[k - 1]! else none

def agreedOn (cands : List (Option Sizes)) (p : String) (nb : Int) : Bool :=
  !cands.isEmpty && cands.all fun s => s.any (·.contains (p, nb))

def ok (m : Meta) (d : Dispatch) (b : Binding) (lo hi : Int) : Bool :=
  b.extent.isNone && lo == b.offset && lo < hi && b.allocLength.any (fun a : Nat => hi ≤ (a : Int)) &&
  match m.calls.get? (d.pid, d.epoch), bufferParams (d.source.getD "").toList.toArray with
  | some cs, some ps => ps.any fun (p, i) => (i : Int) == b.index && agreedOn (candidates cs d) p (hi - lo)
  | _, _ => false

def rows (m : Meta) (d0 d1 : Dispatch) : List (Nat × Int × Int × Int) :=
  (List.range d0.buffers.size).filterMap fun k => do
    let b ← d0.buffers[k]?
    let b1 ← d1.buffers[k]?
    let (lo, hi) ← b1.extent
    if b1.extentSrc == some "kernel-arg" && ok m d0 b lo hi then some (k, b.index, lo, hi) else none

/-- **An extent answered is the array every candidate call passed.** -/
theorem rows_sound {m : Meta} {d0 d1 : Dispatch} {r : Nat × Int × Int × Int} (h : r ∈ rows m d0 d1) :
    ∃ b, d0.buffers[r.1]? = some b ∧ b.index = r.2.1 ∧ b.extent = none ∧ r.2.2.1 = b.offset ∧
      r.2.2.1 < r.2.2.2 ∧ (∃ a : Nat, b.allocLength = some a ∧ r.2.2.2 ≤ (a : Int)) ∧
      ∃ cs ps p, m.calls.get? (d0.pid, d0.epoch) = some cs ∧
        bufferParams (d0.source.getD "").toList.toArray = some ps ∧ ((p, b.index.toNat) ∈ ps.toList) ∧
        0 ≤ b.index ∧ candidates cs d0 ≠ [] ∧
        ∀ s ∈ candidates cs d0, ∃ sz, s = some sz ∧ (p, r.2.2.2 - r.2.2.1) ∈ sz.toList := by
  simp only [rows, List.mem_filterMap, List.mem_range, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨k, _, b, hb, b1, _, ⟨lo, hi⟩, _, hk⟩ := h
  split at hk
  · rename_i hc; simp only [Option.some.injEq] at hk; subst hk
    simp only [Bool.and_eq_true, ok, Option.isNone_iff_eq_none, beq_iff_eq, decide_eq_true_eq,
      Option.any_eq_true] at hc
    obtain ⟨_, ⟨⟨⟨⟨hne, hlo⟩, hlt⟩, ⟨a, ha, hle⟩⟩, hm⟩⟩ := hc
    split at hm
    · rename_i cs ps hcs hps
      simp only [Array.any_eq_true, Bool.and_eq_true, beq_iff_eq, agreedOn, Bool.not_eq_true',
        List.isEmpty_eq_false_iff, List.all_eq_true, Option.any_eq_true] at hm
      obtain ⟨j, hj, hidx, hne', hall⟩ := hm
      refine ⟨b, hb, rfl, hne, hlo, hlt, ⟨a, ha, by simpa using hle⟩, cs, ps, ps[j].1, hcs, hps,
        ?_, by omega, hne', fun s hs => let ⟨sz, hsz, hc⟩ := hall s hs; ⟨sz, hsz, by simpa using hc⟩⟩
      have : (ps[j].1, b.index.toNat) = ps[j] := by rw [← hidx]; simp
      rw [this]; exact Array.getElem_mem_toList hj
    · simp at hm
  · simp at hk

end AIRLean.KernelExtent
