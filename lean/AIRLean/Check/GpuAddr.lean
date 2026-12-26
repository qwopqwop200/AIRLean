import AIRLean.Sem.Ops
import AIRLean.Sem.Events

/-!
# GPU addresses in the witness replay

Translates raw GPU addresses (`⟨0, x⟩`) inside recorded `[lo, hi)` ranges (`GA`) to their
allocation, and answers `ptrtoint` / pointer comparisons with GPU addresses where known and
poison otherwise so replay address encodings never leak into computed values.
-/

namespace AIRLean.Check
open AIRLean.IR AIRLean.Sem

/-- The GPU addresses `[lo, hi)` of allocation `alloc` of address space `space` (a whole `MTLBuffer`). -/
structure GA where
  lo : Nat
  hi : Nat
  alloc : Nat
  space : AddrSpace
  deriving Inhabited, BEq

/-- Translate a raw address inside a recorded range of the same address space to that allocation. -/
def gaPtr (ga : Array GA) (v : Val) : Val :=
  match v with
  | .ptr as ⟨0, x⟩ =>
    match ga.find? fun g => g.space == as && (g.lo : Int) ≤ x && x < g.hi with
    | some g => .ptr as ⟨g.alloc, x - g.lo⟩
    | none => v
  | _ => v

/-- Event `e` with its raw pointer operands translated (`gaPtr`). -/
def gaEvent (ga : Array GA) : ThreadEvent → ThreadEvent
  | .load ty p al l => .load ty (gaPtr ga p) al l
  | .store ty v p al l => .store ty v (gaPtr ga p) al l
  | .atomic op ty p vals l => .atomic op ty (gaPtr ga p) vals l
  | .call n ty args l => .call n ty (args.map (gaPtr ga)) l
  | e => e

/-- The GPU address of `p` as a raw pointer, if known. -/
def gaAddr (ga : Array GA) (p : Ptr) : Option Ptr :=
  if p.alloc == 0 then some p
  else (ga.find? (·.alloc == p.alloc)).bind fun g =>
    if 0 ≤ g.lo + p.off then some ⟨0, g.lo + p.off⟩ else none

/-- Primitives `o` with `ptrtoint` and pointer comparisons on GPU addresses (`gaAddr`), poison where unknown. -/
def gaOps {P : Type} (ga : Array GA) (pz : Ty → Option Val) (o : Ops P) : Ops P :=
  let unknown (t : Ty) : R Val := match pz t with
    | some u => pure u
    | none => throw (.unsupported "an address the recording does not give")
  { o with
    pcast := fun op src dst x => match op, x with
      | .ptrtoint, .ptr as p =>
        match gaAddr ga p with | some q => o.pcast op src dst (.ptr as q) | none => unknown dst
      | _, _ => o.pcast op src dst x
    pcmp := fun c x y => match x, y with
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
  · split at h
    · rename_i g hg; have hp := Array.find?_some hg; simp at h hp
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact .inr ⟨g, Array.mem_of_find?_eq_some hg, rfl, hp.1.1, by congr; omega⟩
    · exact .inl h
  · exact .inl h

/-- `ptrtoint` never gives the replay's own encoding of a pointer into an allocation. -/
theorem gaAddr_some {ga : Array GA} {p q : Ptr} (h : gaAddr ga p = some q) :
    q.alloc = 0 ∧ (p.alloc = 0 ∧ q = p ∨ ∃ g ∈ ga, g.alloc = p.alloc ∧ q.off = g.lo + p.off) := by
  unfold gaAddr at h
  split at h
  · cases h; simp_all
  · cases hg : ga.find? (·.alloc == p.alloc) with
    | none => simp [hg] at h
    | some g =>
      simp only [hg, Option.bind_some] at h; split at h
      · cases h; exact ⟨rfl, .inr ⟨g, Array.mem_of_find?_eq_some hg, by simpa using Array.find?_some hg, rfl⟩⟩
      · cases h

end AIRLean.Check
