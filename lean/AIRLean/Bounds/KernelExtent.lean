import AIRLean.Rec.Recording

/-!
# Extents of `mx.fast.metal_kernel` arrays, checked

The extent of the array an `mx.fast.metal_kernel` call passed for a parameter makes the bytes of
the binding's MTLBuffer outside it stale for stage B (`Rec.Case`, "kernel-arg"), which can make a
read of them DEFINITE. `Rec.attachKernelExtents` attaches them from the pyhook's call marks
(`Meta.calls`); it was Python's (`airlean/record/reader.py`, now `tests/recording_ref.py` `attach_kernel_extents`, the
reference `tests/hazard/test_hazard_bind.py` compares with). `hazardcheck`
`kernel_extents` answers the extents it attaches to a recording's lines (`HazardBindRead`), each
one only when `ok` holds of it. `rows_sound`: an extent answered for a binding starts at the
binding's offset, is not empty, ends within its MTLBuffer, replaces no extent, and its length is
the size that every call of the kernel the launch can come from (a call of a name the kernel can
be, or of no name, made before it, with its grid or an unknown one: `candidates`) gave the
parameter the kernel's source declares at the binding's index. That is the recording model of
the call marks; the marks themselves are the pyhook's.
-/

namespace AIRLean.KernelExtent
open AIRLean.Rec

/-- The sizes of the calls launch `d` can come from, one per (name, grid) group of `cs`: of a
name the kernel can be (or of none), made before `d`, with its grid (or an unknown one); for
each, the sizes every call of the group up to `d` agrees on. -/
def candidates (cs : Array Calls) (d : Dispatch) : List (Option Sizes) :=
  cs.toList.filterMap fun c =>
    if c.name.any (!ofKernel d.kernel ·) then none else
    let k := (c.seqs.filter (· ≤ d.seq)).size
    if 0 < k && c.grid.all (· == d.grid) then some c.agreed[k - 1]! else none

/-- There is a candidate call and every one gave parameter `p` `nb` bytes. -/
def agreedOn (cands : List (Option Sizes)) (p : String) (nb : Int) : Bool :=
  !cands.isEmpty && cands.all fun s => s.any (·.contains (p, nb))

/-- Binding `b` of launch `d`, as its line has it, may take the extent `[lo, hi)`. -/
def ok (m : Meta) (d : Dispatch) (b : Binding) (lo hi : Int) : Bool :=
  b.extent.isNone && lo == b.offset && lo < hi && b.allocLength.any (fun a : Nat => hi ≤ (a : Int)) &&
  match m.calls.get? (d.pid, d.epoch), bufferParams (d.source.getD "").toList.toArray with
  | some cs, some ps => ps.any fun (p, i) => (i : Int) == b.index && agreedOn (candidates cs d) p (hi - lo)
  | _, _ => false

/-- `[position, index, lo, hi]` of the bindings of `d1` (launch `d0` with the extents
`Rec.attachKernelExtents` attached) that got a "kernel-arg" extent `ok` holds of. -/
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
  simp only [rows, List.mem_filterMap, List.mem_range] at h
  obtain ⟨k, _, hk⟩ := h
  cases hb : d0.buffers[k]? with
  | none => simp [hb] at hk
  | some b =>
    cases hb1 : d1.buffers[k]? with
    | none => simp [hb, hb1] at hk
    | some b1 =>
      cases he : b1.extent with
      | none => simp [hb, hb1, he] at hk
      | some e =>
        obtain ⟨lo, hi⟩ := e
        simp only [hb, hb1, he, Option.bind_eq_bind, Option.bind_some] at hk
        split at hk
        · rename_i hc
          simp only [Option.some.injEq] at hk
          subst hk
          simp only [Bool.and_eq_true] at hc
          obtain ⟨_, hok⟩ := hc
          simp only [ok, Bool.and_eq_true, Option.isNone_iff_eq_none, beq_iff_eq, decide_eq_true_eq,
            Option.any_eq_true] at hok
          obtain ⟨⟨⟨⟨hne, hlo⟩, hlt⟩, ⟨a, ha, hle⟩⟩, hm⟩ := hok
          split at hm
          · rename_i cs ps hcs hps
            simp only [Array.any_eq_true] at hm
            obtain ⟨j, hj, hpj⟩ := hm
            simp only [Bool.and_eq_true, beq_iff_eq, agreedOn, Bool.not_eq_true', List.isEmpty_eq_false_iff,
              List.all_eq_true, Option.any_eq_true] at hpj
            obtain ⟨hidx, hne', hall⟩ := hpj
            refine ⟨b, hb, rfl, hne, hlo, hlt, ⟨a, ha, by simpa using hle⟩, cs, ps, ps[j].1, hcs, hps, ?_, ?_, hne', ?_⟩
            · have : (ps[j].1, b.index.toNat) = ps[j] := by
                rw [← hidx]; simp
              rw [this]
              exact Array.getElem_mem_toList hj
            · omega
            · intro s hs
              obtain ⟨sz, hsz, hc⟩ := hall s hs
              exact ⟨sz, hsz, by simpa using hc⟩
          · simp at hm
        · simp at hk

end AIRLean.KernelExtent
