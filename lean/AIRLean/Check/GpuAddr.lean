import AIRLean.Sem.Ops
import AIRLean.Sem.Events

/-!
# GPU addresses in the witness replay

The replay gives every allocation its own address encoding (`Sem.Mem`: `id · 2^40 + 2^39 +
off`); the GPU's address of a byte of an `MTLBuffer` is its `gpuAddress` plus the offset. The
recording gives each binding's and resource's `gpuAddress + offset` at record time
(`Binding.gpuAddress`), so for an allocation that is a whole `MTLBuffer` with a recorded address
the GPU's addresses are known: the range `[lo, hi)` of `GA` (`lo` its byte 0's address, `hi -
lo` its length). Where they are, the replay uses them:

* an access through a raw address (`⟨0, x⟩`: a GPU address the host stored without a pointer
  fixup, or an integer turned into a pointer) inside a range is an access of that allocation at
  `x - lo` (`gaEvent`, as `machine.translate_gpu_address`); outside every range it stays raw,
  which the memory model does not follow ("cannot check");
* `ptrtoint` of a pointer gives its GPU address: a raw one its own, one into a range's allocation
  `lo + off`, any other one (threadgroup or private memory, a view, a buffer without a recorded
  address) an unknown value (`gaOps`: poison), as the GPU's address there is not recorded;
* a pointer comparison compares GPU addresses where both are known, offsets within one
  allocation, and is unknown otherwise.

So a value computed from addresses is the GPU's or unknown, never the replay's own encoding. The
ranges come from recorded addresses only; two that overlap (a recording that cannot be right)
give no table. -/

namespace AIRLean.Check
open AIRLean.IR AIRLean.Sem

/-- The GPU addresses `[lo, hi)` of allocation `alloc` of address space `space` (a whole
`MTLBuffer`). -/
structure GA where
  lo : Nat
  hi : Nat
  alloc : Nat
  space : AddrSpace
  deriving Inhabited, BEq

/-- An access through `v`: a raw address of address space `as` inside a range of that space is
a pointer into the range's allocation. -/
def gaPtr (ga : Array GA) (v : Val) : Val :=
  match v with
  | .ptr as ⟨0, x⟩ =>
    match ga.find? fun g => g.space == as && (g.lo : Int) ≤ x && x < g.hi with
    | some g => .ptr as ⟨g.alloc, x - g.lo⟩
    | none => v
  | _ => v

/-- Event `e` with the raw addresses it accesses through translated (`gaPtr`). -/
def gaEvent (ga : Array GA) (e : ThreadEvent) : ThreadEvent :=
  match e with
  | .load ty p al l => .load ty (gaPtr ga p) al l
  | .store ty v p al l => .store ty v (gaPtr ga p) al l
  | .atomic op ty p vals l => .atomic op ty (gaPtr ga p) vals l
  | .call n ty args l => .call n ty (args.map (gaPtr ga)) l
  | e => e

/-- The GPU address of `p` as a raw pointer, if known. -/
def gaAddr (ga : Array GA) (p : Ptr) : Option Ptr :=
  if p.alloc == 0 then some p
  else match ga.find? (·.alloc == p.alloc) with
    | some g => if 0 ≤ g.lo + p.off then some ⟨0, g.lo + p.off⟩ else none
    | none => none

/-- Primitives `o` with `ptrtoint` and pointer comparisons on GPU addresses (`gaAddr`); poison
(`pz`: the poison of a lane type) where those are not known. -/
def gaOps {P : Type} (ga : Array GA) (pz : Ty → Option Val) (o : Ops P) : Ops P :=
  let unknown (t : Ty) : R Val := match pz t with
    | some u => pure u
    | none => throw (.unsupported "an address the recording does not give")
  { o with
    pcast := fun op src dst x =>
      match op, x with
      | .ptrtoint, .ptr as p =>
        match gaAddr ga p with
        | some q => o.pcast op src dst (.ptr as q)
        | none => unknown dst
      | _, _ => o.pcast op src dst x
    pcmp := fun c x y =>
      match x, y with
      | .ptr as p, .ptr bs q =>
        match gaAddr ga p, gaAddr ga q with
        | some p', some q' => o.pcmp c (.ptr as p') (.ptr bs q')
        | _, _ => if p.alloc == q.alloc then o.pcmp c x y else unknown (.int 1)
      | _, _ => o.pcmp c x y }

/-- `gaPtr` moves only a raw address inside a range, to that range's allocation. -/
theorem gaPtr_raw {ga : Array GA} {as : AddrSpace} {a : Nat} {off : Int} {v : Val}
    (h : gaPtr ga v = .ptr as ⟨a, off⟩) (ha : a ≠ 0) :
    v = .ptr as ⟨a, off⟩ ∨ ∃ g ∈ ga, g.alloc = a ∧ g.space = as ∧ v = .ptr as ⟨0, g.lo + off⟩ := by
  unfold gaPtr at h
  split at h
  · rename_i as' x
    split at h
    · rename_i g hg
      have hm := Array.mem_of_find?_eq_some hg
      have hp := Array.find?_some hg
      simp at h hp
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact .inr ⟨g, hm, rfl, hp.1.1, by congr; omega⟩
    · exact .inl h
  · exact .inl h

/-- `ptrtoint` never gives the replay's own encoding of a pointer into an allocation: the GPU
address of a range's allocation, a raw address, or poison. -/
theorem gaAddr_some {ga : Array GA} {p q : Ptr} (h : gaAddr ga p = some q) :
    q.alloc = 0 ∧ (p.alloc = 0 ∧ q = p ∨ ∃ g ∈ ga, g.alloc = p.alloc ∧ q.off = g.lo + p.off) := by
  unfold gaAddr at h
  split at h
  · cases h; rename_i h0; simp at h0; exact ⟨h0, .inl ⟨h0, rfl⟩⟩
  · split at h
    · rename_i g hg
      split at h
      · cases h
        exact ⟨rfl, .inr ⟨g, Array.mem_of_find?_eq_some hg, by simpa using (Array.find?_some hg), rfl⟩⟩
      · cases h
    · cases h

end AIRLean.Check
