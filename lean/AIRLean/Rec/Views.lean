import AIRLean.Rec.Case

/-!
# Views of one MTLBuffer that no device view covers (`Rec.FinderCase.views`)

Bindings with logical lengths are an allocation each (`Machine._setup_args`), on the store of
their `MTLBuffer` from `sbase` on; they share its bytes, byte states and race records
(`_link_views`; `Machine.rec` keys the records by store offset). When no single device view is
the whole store, the finder's case holds the store in an allocation made for it (`holder`): every
view of the store is a view into it at its `sbase`, as `Cfg.view` makes a view's accesses the
holder's. The holder is not bound: the kernel reaches its bytes through the views alone. Its
race records are the interpreter's shared ones: written through a device view (`Alloc.trk_w`),
read through one when a binding of the store is writable (`trk_r`); an access through a constant
view is not recorded (`Run.access`). A race names the view of the access that makes it, at the
word's offset in that view (`Machine._race`: `w * 4 - a.sbase`; `FT.via`).

Only plain bindings are held so: not a sparse store, no resource sharing the store, a view's start
a multiple of 4, and a launch without stored pointers or textures.
-/

namespace AIRLean.Rec.Views
open Lean AIRLean.Rec.Case

/-- Why the views `ks` of store `st` cannot share a holder made for them, or none. -/
def holdable (s : Setup) (st : Nat) (ks : Array Nat) : Option String :=
  if s.stores[st]!.sp.isSome then some "a sparse store"
  else if ks.any fun k => s.allocs[k]!.kind != "buffer" || s.allocs[k]!.resource then
    some "an allocation other than a binding"
  -- (a race names the view at the word's offset there, which the view's start keeps whole)
  else if ks.any fun k => s.allocs[k]!.sbase % 4 != 0 then some "a view at an unaligned offset"
  else if !s.slots.isEmpty then some "a stored pointer"
  else if !s.texs.isEmpty then some "a texture"
  else none

/-- The race records of the holder of views `ks` (`Alloc.trk_w`, `trk_r` of its device views). -/
def tracks (s : Setup) (ks : Array Nat) : Bool × Bool :=
  let w := ks.any fun k => s.allocs[k]!.space == 1
  (w, w && s.views.any fun v => ks.contains v.alloc && s.wflags[v.wflag]!)

/-- The holder made for views `ks` of store `st` as case allocation `k` (its bytes `a<k>.bin`):
named as the first view, in the device space, from the store's first byte. -/
def holderJson (s : Setup) (k st : Nat) (ks : Array Nat) (state : Array (UInt8 × Nat × Nat)) : Json :=
  let a := s.allocs[ks[0]!]!
  let (w, r) := tracks s ks
  Json.mkObj ([("id", toJson k), ("name", toJson a.name), ("kind", toJson "buffer"), ("space", toJson 1),
    ("size", toJson s.stores[st]!.size), ("file", toJson s!"a{k}.bin"),
    ("generated", pairs (runs state 2)), ("stale", pairs (runs state 4)),
    ("holder", Json.arr #[toJson w, toJson r])] ++
    (if a.abase != a.sbase then [("abase", toJson (a.abase - a.sbase))] else []) ++
    (match a.storeId with | some sid => [("store", toJson sid)] | none => []))

/-- The holder's entry in the setup's allocations (`FinderCase.finderOf`'s `table`). -/
def holderInfo (s : Setup) (st : Nat) (ks : Array Nat) : Json :=
  let a := s.allocs[ks[0]!]!
  Json.mkObj [("name", toJson a.name), ("size", toJson s.stores[st]!.size), ("space", toJson 1),
    ("kind", toJson "buffer"), ("abase", toJson (a.abase - a.sbase)), ("store", toJson a.storeId),
    ("ext_in", .null), ("ext_src", .null), ("resource", toJson false), ("sbase", toJson 0),
    ("view", .null), ("holder", toJson true)]

end AIRLean.Rec.Views
