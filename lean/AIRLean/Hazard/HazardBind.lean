/-!
# What a dispatch's recorded bindings and its AIR say together

The facts the inter-dispatch checker takes from a dispatch line and the AIR facts of its kernel
(`HazardAir`), without running it. They were Python's (`airlean/hazard/bindings.py`, and
the fence kernels, custom-kernel outputs and untainting of `airlean/hazard/{order,unwritten}.py` and
`airlean/record/reader.py`), now the references in `tests/bindings_ref.py` that `tests/hazard/test_hazard_bind.py`
compares with; `hazardcheck` now reads the lines itself (`HazardBindRead.lean`):
* the MTLBuffers a dispatch may reach through stored GPU addresses (`pointerTargets`): none when
  its kernel cannot form a pointer from data, else the targets of the pointer fixups (a fixup in
  a binding the kernel does not declare is stale encoder state) and, when there are some or the
  declared arguments are unknown, the resources;
* per buffer: the dispatch cannot access it (`noAccess`: every binding is undeclared or unused,
  and it is no pointer target), only reads it (`onlyReads`), may write it (`mayWrite`: some
  binding is not declared read-only, access `read` or the constant address space, what Metal's
  hazard tracking goes by); the pair code `raceMode` of `HazardPairs.Obs`;
* the MLX fast-synch fence kernels (`fenceOf`: `fence_update` / `fence_wait` by name, buffer(0)
  the fence word, the setBytes value at index 1);
* the outputs of an `mx.fast.metal_kernel` launch, which MLX allocates uninitialised
  (`outputs`): declared, not declared read-only (MLX declares every input `const`), bound once,
  over the array's extent (`kernel-arg`) or the rest of the MTLBuffer;
* the bytes of a GPU copy taken with dispatches that may have run in between (`unordered`) that
  none of those may write (`untaint`): the binding keeps its bytes up to the first GPU address
  of an MTLBuffer one of them may write (`mayWriteBuffers`), and the bytes before its offset
  only when none of them is there.

Unknown facts (no AIR, a kernel the AIR says can form pointers, an `(unsupported)` origin, a
line two dispatches share) always answer the weaker way: may write, may access, nothing made
exact, no output. Theorems: `mayWrite_false` (a binding read as never written is declared
read-only by the AIR at every index it is bound at: `HazardRules.race_definite`'s may-write
edges rest on it), `raceMode_zero`, `fence_complete` (every launch of an MLX fence kernel is
one: the cap of `HazardRules` on processes that run them needs all of them),
`outputs_spec` (the unwritten-read premise) and `untaint_disjoint` (a byte made exact lies in
no MTLBuffer an unordered dispatch may write).
-/

namespace AIRLean.HazardBind

/-- The AIR facts of a kernel's buffer arguments (`HazardAir.modes`) and whether it can form a
pointer from data (`HazardAir.formsPointers`). -/
structure Air where
  ro : List Nat
  declared : List Nat
  unused : List Nat
  declaredRo : List Nat
  types : List (Nat × String)
  forms : Bool
  texRo : List Nat := []
  texDeclared : List Nat := []
  texUnused : List Nat := []
  texDeclaredRo : List Nat := []

/-- A recorded binding as these facts read it. -/
structure Bind where
  index : Int
  bid : String
  offset : Nat := 0
  length : Nat := 0
  alloc : Option Nat := none
  gpu : Option Nat := none
  extent : Option (Int × Int) := none
  extentSrc : Option String := none
  /-- the binding has bytes (`dispatch.stored`) -/
  stored : Bool := false
  /-- the dispatches that may have run between its GPU copy and it -/
  unordered : Option (List Int) := none

/-- A pointer fixup as Python's dict read it: its target, whether it is `in` a buffer, and its
`index` (none: absent or null; `some none`: not a natural number). -/
structure Fixup where
  target : Option String
  inBuffer : Bool
  index : Option (Option Nat)

/-- A dispatch line as these facts read it. -/
structure Line where
  kernel : String
  origin : String
  /-- it has a non-empty source -/
  source : Bool
  buffers : List Bind
  resources : List Bind
  fixups : List Fixup
  /-- the first four bytes, little-endian, of its setBytes argument at index 1 -/
  value1 : Option Nat := none
  /-- buffer-backed textures bound by this launch: `(texture_index, backing_buffer_id)` -/
  texBindings : List (Nat × String) := []

/-- Index `i` (an `Int`) is in `l`. -/
def has (l : List Nat) (i : Int) : Bool := decide (0 ≤ i) && l.contains i.toNat

def sub (s t : String) : Bool := (s.splitOn t).length > 1

/-- Words of `origin` that say the pipeline is not modelled (`Verdict.Guards.notInterpreted`):
`textures-bound(unsupported)` is modelled by Stage B and AIR texture modes, so it does not drop
AIR facts. -/
def hasOtherUnsupported (origin : String) : Bool :=
  (origin.splitOn " ").any fun w => w.endsWith "(unsupported)" && w != "textures-bound(unsupported)"

/-- The kernel's AIR facts, unless the launch is not one the AIR describes (`(unsupported)` other
than `textures-bound(unsupported)`). -/
def modesOf (d : Line) (a : Option Air) : Option Air := if hasOtherUnsupported d.origin then none else a

def skips (decl : Option (List Nat)) (f : Fixup) : Bool :=
  match decl with
  | some ds => f.inBuffer && match f.index with
    | some (some n) => !ds.contains n
    | some none => true
    | none => false
  | none => false

def targets (d : Line) (decl : Option (List Nat)) : List String :=
  let out := d.fixups.filterMap fun f => if skips decl f then none else f.target
  if !out.isEmpty || decl.isNone then out ++ d.resources.filterMap fun r => if r.bid.isEmpty then none else some r.bid
  else out

/-- `bindings_ref.pointer_targets`. -/
def pointerTargets (d : Line) (a : Option Air) : List String :=
  match modesOf d a with
  | some m => if m.forms then targets d (some m.declared) else []
  | none => targets d none

/-- The indices `d` binds buffer `bid` at. -/
def idx (d : Line) (bid : String) : List Int := (d.buffers.filter (·.bid == bid)).map (·.index)

/-- The texture indices `d` binds buffer-backed textures backed by `bid` at. -/
def texIdx (d : Line) (bid : String) : List Nat := (d.texBindings.filter (·.2 == bid)).map (·.1)

/-- `bindings_ref.only_reads`. -/
def onlyReads (d : Line) (a : Option Air) (bid : String) : Bool :=
  !(pointerTargets d a).contains bid && match modesOf d a with
    | some m =>
      (!(idx d bid).isEmpty || !(texIdx d bid).isEmpty) &&
      (idx d bid).all (fun i => has m.ro i || !has m.declared i) &&
      (texIdx d bid).all (fun j => m.texRo.contains j || !m.texDeclared.contains j)
    | none => false

/-- `bindings_ref.no_access`. -/
def noAccess (d : Line) (a : Option Air) (bid : String) : Bool :=
  bid != "\x00" && bid != "" && !(pointerTargets d a).contains bid && match modesOf d a with
    | some m =>
      (idx d bid).all (fun i => !has m.declared i || has m.unused i) &&
      (texIdx d bid).all (fun j => !m.texDeclared.contains j || m.texUnused.contains j)
    | none => false

/-- Whether Metal's automatic hazard tracking treats a dispatch's binding of `bid` as
writable: declared non-read-only at some bound buffer or buffer-backed texture index (or
unknown line/AIR, or not directly bound). Does not include pointer-fixup-only targets on a
read-only binding, keeping `CmdOrderFast.trackedEdges` conservative. -/
def trackedMayWrite (d : Option Line) (a : Option Air) (bid : String) : Bool :=
  match d with
  | none => true
  | some l => match modesOf l a with
    | none => true
    | some m =>
      ((idx l bid).isEmpty && (texIdx l bid).isEmpty) ||
      !(idx l bid).all (has m.declaredRo) ||
      !(texIdx l bid).all (m.texDeclaredRo.contains ·)

/-- `bindings_ref.may_write` of a dispatch (none: it has no line): true when Metal's declared
bindings may write `bid` or `bid` is a pointer-fixup/resource target of a pointer-forming
kernel. -/
def mayWrite (d : Option Line) (a : Option Air) (bid : String) : Bool :=
  match d with
  | none => true
  | some l => (pointerTargets l a).contains bid || trackedMayWrite (some l) a bid

/-- An operation of the trace: a dispatch (its line, if one, and its kernel's AIR facts) or a
blit (the uid it writes). -/
inductive OpK where
  | dispatch (d : Option Line) (a : Option Air)
  | blit (dst : Option Nat)

/-- Whether Metal's automatic hazard tracking treats operation `k` as writing uid `u`
(MTLBuffer `bid`), for `CmdOrderFast.trackedEdges`. -/
def opTrackedMayWrite (k : OpK) (u : Nat) (bid : String) : Bool :=
  match k with
  | .dispatch d a => trackedMayWrite d a bid
  | .blit dst => dst == some u

/-- `bindings_ref.may_write` of operation `k` on uid `u` (MTLBuffer `bid`). -/
def opMayWrite (k : OpK) (u : Nat) (bid : String) : Bool :=
  match k with
  | .dispatch d a => mayWrite d a bid
  | .blit dst => dst == some u

/-- `bindings_ref.race_mode`: 0 when the operation cannot access the buffer, else 1, + 2 when it
may write it, + 4 when it only reads it (`HazardPairs.Obs`). -/
def raceMode (k : OpK) (u : Nat) (bid : String) : Nat :=
  match k with
  | .dispatch d a =>
    if (d.map (noAccess · a bid)).getD false then 0
    else 1 + 2 * (mayWrite d a bid).toNat + 4 * ((d.map (onlyReads · a bid)).getD false).toNat
  | .blit dst => 1 + 2 * (dst == some u).toNat

/-! ## MLX fence kernels -/

/-- `bindings_ref.FENCE_KERNELS`. -/
def fenceKernels : List String := ["fence_update", "fence_wait"]

/-- `bindings_ref.fence_kernels` of one operation whose line is `d` and whose bindings are `bufs` (uid,
MTLBuffer): (is `fence_update`, the fence word's uid when one uid holds buffer(0), the value). -/
def fenceOf (d : Line) (bufs : List (Nat × String)) : Option (Bool × Option Nat × Option Nat) :=
  if !fenceKernels.contains d.kernel then none else
  let us := match (d.buffers.find? (·.index == 0)).map (·.bid) with
    | some b => (bufs.filter (·.2 == b)).map (·.1)
    | none => []
  some (d.kernel == "fence_update", (match us with | [u] => some u | _ => none), d.value1)

/-- **Every launch of an MLX fence kernel is one.** -/
theorem fence_complete (d : Line) (bufs : List (Nat × String)) (h : d.kernel ∈ fenceKernels) :
    (fenceOf d bufs).isSome := by
  simp [fenceOf, h]

/-! ## Outputs of an `mx.fast.metal_kernel` launch -/

/-- An output: its MTLBuffer, argument index, extent `[lo, hi)` and element type. -/
structure Out where
  bid : String
  index : Int
  lo : Int
  hi : Int
  ty : Option String

/-- `bindings_ref.custom`. -/
def custom (d : Line) : Bool := d.kernel.startsWith "custom_kernel_" && d.source

/-- The extent of an output binding: the array's (`kernel-arg`), else the rest of the MTLBuffer. -/
def outRange (b : Bind) : Int × Int :=
  match b.extentSrc, b.extent with
  | some "kernel-arg", some e => e
  | _, _ => (b.offset, (b.alloc.filter (· != 0)).getD (b.offset + b.length))

/-- The output candidates of `bs`: the first binding of each MTLBuffer that is declared and
not declared read-only. -/
def outsOf (m : Air) : List Bind → List Out → List Out
  | [], acc => acc.reverse
  | b :: bs, acc =>
    if has m.declared b.index && !has m.declaredRo b.index && !b.bid.isEmpty && !acc.any (·.bid == b.bid) then
      let (lo, hi) := outRange b
      outsOf m bs (⟨b.bid, b.index, lo, hi, m.types.lookup b.index.toNat⟩ :: acc)
    else outsOf m bs acc

/-- `bindings_ref.outputs` of a custom-kernel launch (none of another): none when an output's
MTLBuffer is also bound at another buffer or texture index (not a fresh output). -/
def outputs (d : Line) (a : Option Air) : List Out :=
  if !custom d then [] else
  match modesOf d a with
  | none => []
  | some m =>
    if m.forms then [] else
    let os := outsOf m d.buffers []
    if os.any (fun o => (d.buffers.filter (·.bid == o.bid)).length > 1 || d.texBindings.any (·.2 == o.bid))
    then [] else os

theorem outsOf_spec (m : Air) : ∀ (bs : List Bind) (acc : List Out) (o : Out),
    o ∈ outsOf m bs acc → o ∈ acc ∨ ∃ b ∈ bs, b.bid = o.bid ∧ b.index = o.index ∧
      has m.declared b.index = true ∧ has m.declaredRo b.index = false ∧ (o.lo, o.hi) = outRange b
  | [], acc, o, h => by simp [outsOf] at h; exact .inl h
  | b :: bs, acc, o, h => by
    simp only [outsOf] at h
    split at h
    · rename_i hc
      rcases outsOf_spec m bs _ o h with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
          exact .inr ⟨b, List.mem_cons_self, rfl, rfl, hc.1.1.1, hc.1.1.2, rfl⟩
        · exact .inl h
      · obtain ⟨b', hb, h⟩ := h
        exact .inr ⟨b', List.mem_cons_of_mem _ hb, h⟩
    · rcases outsOf_spec m bs acc o h with h | ⟨b', hb, h⟩
      · exact .inl h
      · exact .inr ⟨b', List.mem_cons_of_mem _ hb, h⟩

/-- **The unwritten-read premise.** An output is one of a custom kernel's launch whose AIR facts
are known and say it cannot form pointers from data; its MTLBuffer is bound at that index only
(and not aliased by a buffer-backed texture), which the AIR declares and does not declare
read-only, and its extent is the binding's. -/
theorem outputs_spec {d : Line} {a : Option Air} {o : Out} (h : o ∈ outputs d a) :
    custom d = true ∧ ∃ m, modesOf d a = some m ∧ m.forms = false ∧
      (d.buffers.filter (·.bid == o.bid)).length ≤ 1 ∧
      d.texBindings.any (·.2 == o.bid) = false ∧
      ∃ b ∈ d.buffers, b.bid = o.bid ∧ b.index = o.index ∧ has m.declared b.index = true ∧
        has m.declaredRo b.index = false ∧ (o.lo, o.hi) = outRange b := by
  unfold outputs at h
  by_cases hc : custom d = true
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    refine ⟨hc, ?_⟩
    cases hm : modesOf d a with
    | none => simp [hm] at h
    | some m =>
      simp only [hm] at h
      by_cases hf : m.forms = true
      · simp [hf] at h
      · simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
        split at h
        · simp at h
        · rename_i hany
          have ho : ¬ ((decide ((d.buffers.filter (·.bid == o.bid)).length > 1) ||
              d.texBindings.any (·.2 == o.bid)) = true) :=
            fun hbad => hany (List.any_eq_true.mpr ⟨o, h, hbad⟩)
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt, Bool.not_eq_true] at ho
          refine ⟨m, rfl, by simpa using hf, ho.1, ho.2, ?_⟩
          rcases outsOf_spec m d.buffers [] o h with h | h
          · simp at h
          · exact h
  · simp [hc] at h

/-! ## Valid bytes of a GPU copy -/

/-- GPU virtual addresses `[lo, hi)` of the whole MTLBuffer of binding `b` (`bindings_ref._extent`). -/
def extentOf (b : Bind) : Option (Int × Int) :=
  b.gpu.map fun g => ((g : Int) - b.offset, (g : Int) - b.offset + max (b.alloc.getD 0) (b.offset + b.length))

/-- The buffer ids dispatch `d` may write (`bindings_ref.may_write_buffers`): those bound at a
declared, used argument not declared read-only; none when unknown (no AIR, a kernel that can
form pointers from data, heaps or textures). -/
def mayWriteBuffers (d : Line) (a : Option Air) : Option (List String) :=
  if sub d.origin "useHeap" || sub d.origin "textures-bound" then none else
  match modesOf d a with
  | none => none
  | some m => if m.forms then none else
    some ((d.buffers.filter fun b => has m.declared b.index && !has m.unused b.index && !has m.declaredRo b.index).map (·.bid))

/-- The address ranges of the MTLBuffers dispatch `q` may write (`bindings_ref._written`). -/
def written : Option (Line × Option Air) → Option (List (Int × Int))
  | none => none
  | some (l, a) => do
    let bids ← mayWriteBuffers l a
    ((l.buffers ++ l.resources).filter (bids.contains ·.bid)).mapM extentOf

/-- The first address at or after `at` that a range of `rs` meeting `[lo0, hi0)` covers, else `hi0`. -/
def cutOf (lo0 hi0 a0 : Int) : List (Int × Int) → Int
  | [] => hi0
  | (lo, hi) :: rs => if hi > lo0 && lo < hi0 && hi > a0 then min lo (cutOf lo0 hi0 a0 rs) else cutOf lo0 hi0 a0 rs

/-- `bindings_ref.untaint_unordered` of binding `b`, `peer q` the line and AIR facts of dispatch
`q` of its image: (the bytes kept from its offset, whether the bytes before it are kept), or
none when it stays as it is. -/
def untaint (b : Bind) (peer : Int → Option (Line × Option Air)) : Option (Int × Bool) :=
  match b.unordered, extentOf b with
  | some u, some (lo0, hi0) =>
    if u.isEmpty || !b.stored || u.contains (-1) then none else
    match u.mapM fun q => written (peer q) with
    | none => none
    | some rs =>
      let a0 := lo0 + b.offset
      let cut := cutOf lo0 hi0 a0 rs.flatten
      if cut ≤ a0 then none
      else some (cut - a0, !rs.flatten.any fun (lo, hi) => decide (lo < a0) && decide (hi > lo0))
  | _, _ => none

theorem mapM_some {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {rs : List β}, l.mapM f = some rs → ∀ x ∈ l, ∃ r ∈ rs, f x = some r
  | [], _, _, x, hx => by simp at hx
  | y :: l, rs, h, x, hx => by
    simp only [List.mapM_cons, bind, Option.bind] at h
    cases hy : f y with
    | none => simp [hy] at h
    | some r =>
      cases hl : l.mapM f with
      | none => simp [hy, hl] at h
      | some rs' =>
        simp [hy, hl, pure] at h
        subst h
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨r, List.mem_cons_self, hy⟩
        · obtain ⟨r', hr, h⟩ := mapM_some hl x hx
          exact ⟨r', List.mem_cons_of_mem _ hr, h⟩

theorem cutOf_le (lo0 hi0 a0 : Int) : ∀ rs, cutOf lo0 hi0 a0 rs ≤ hi0
  | [] => Int.le_refl _
  | (lo, hi) :: rs => by
    simp only [cutOf]
    split
    · exact Int.le_trans (Int.min_le_right _ _) (cutOf_le lo0 hi0 a0 rs)
    · exact cutOf_le lo0 hi0 a0 rs

/-- Every range of `rs` is outside `[at, cutOf ..)` when `lo0 ≤ at`. -/
theorem cutOf_disjoint (lo0 hi0 a0 : Int) (hat : lo0 ≤ a0) :
    ∀ rs, ∀ r ∈ rs, r.2 ≤ a0 ∨ cutOf lo0 hi0 a0 rs ≤ r.1
  | [], _, h => by simp at h
  | (lo, hi) :: rs, r, h => by
    simp only [cutOf]
    rcases List.mem_cons.mp h with rfl | h
    · split
      · exact .inr (Int.min_le_left _ _)
      · rename_i hn
        simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at hn
        by_cases h1 : hi > lo0
        · by_cases h2 : lo < hi0
          · exact .inl (Int.not_lt.mp (hn ⟨h1, h2⟩))
          · exact .inr (Int.le_trans (cutOf_le lo0 hi0 a0 rs) (Int.not_lt.mp h2))
        · exact .inl (Int.le_trans (Int.not_lt.mp h1) hat)
    · rcases cutOf_disjoint lo0 hi0 a0 hat rs r h with h | h
      · exact .inl h
      · split
        · exact .inr (Int.le_trans (Int.min_le_right _ _) h)
        · exact .inr h

/-- **A byte made exact lies in no MTLBuffer an unordered dispatch may write.** When `untaint`
keeps `n` bytes from the binding's offset (GPU address `at`), every dispatch the copy's
`unordered` names has a line whose AIR facts give the buffers it may write, every one of their
address ranges ends at or before `at` or starts at or after `at + n`; and when it keeps the
bytes before the offset, none of the ranges reaches into `[lo, at)` of the binding's MTLBuffer. -/
theorem untaint_disjoint {b : Bind} {peer : Int → Option (Line × Option Air)} {n : Int} {keep : Bool}
    (h : untaint b peer = some (n, keep)) :
    ∃ u lo0 hi0, b.unordered = some u ∧ extentOf b = some (lo0, hi0) ∧ ¬ (-1) ∈ u ∧ 0 < n ∧
      ∀ q ∈ u, ∃ rs, written (peer q) = some rs ∧ ∀ r ∈ rs,
        (r.2 ≤ lo0 + b.offset ∨ lo0 + b.offset + n ≤ r.1) ∧
        (keep = true → ¬ (r.1 < lo0 + b.offset ∧ r.2 > lo0)) := by
  unfold untaint at h
  split at h
  · rename_i u lo0 hi0 hu he
    split at h; · simp at h
    rename_i hn1
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hn1
    split at h; · simp at h
    rename_i rs hrs
    simp only at h
    split at h; · simp at h
    rename_i hc
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨u, lo0, hi0, hu, he, by simpa using hn1.2, by omega, ?_⟩
    intro q hq
    obtain ⟨r, hr, hrq⟩ := mapM_some hrs q hq
    refine ⟨r, hrq, fun x hx => ⟨?_, ?_⟩⟩
    · have hm : x ∈ rs.flatten := List.mem_flatten.mpr ⟨r, hr, hx⟩
      have hb : lo0 ≤ lo0 + b.offset := by omega
      rcases cutOf_disjoint lo0 hi0 _ hb _ x hm with h | h
      · exact .inl h
      · exact .inr (by omega)
    · intro hk ⟨h1, h2⟩
      have hk' := hk
      simp at hk'
      have := hk' r hr x.1 x.2 (by simpa using hx) h1
      omega
  · simp at h

/-! ## May-write and no-access -/

/-- **A binding read as never written is no pointer target and is declared read-only at every
buffer and buffer-backed texture index.** `mayWrite` is false only for a dispatch with a line
whose AIR facts are known, where the buffer is not a pointer target and is bound at least once
(as a raw buffer or buffer-backed texture), each time at an argument the AIR declares read-only
(`read`, `sample`, or `constant` address space). -/
theorem mayWrite_false {d : Option Line} {a : Option Air} {bid : String} (h : mayWrite d a bid = false) :
    ∃ l m, d = some l ∧ modesOf l a = some m ∧ bid ∉ pointerTargets l a ∧
      (idx l bid ≠ [] ∨ texIdx l bid ≠ []) ∧
      (∀ i ∈ idx l bid, has m.declaredRo i = true) ∧
      (∀ j ∈ texIdx l bid, m.texDeclaredRo.contains j = true) := by
  unfold mayWrite trackedMayWrite at h
  cases d with
  | none => simp at h
  | some l =>
    cases hm : modesOf l a with
    | none => simp [hm] at h
    | some m =>
      simp only [hm, Bool.or_eq_false_iff, Bool.and_eq_false_iff, List.isEmpty_eq_false_iff,
        Bool.not_eq_false', List.all_eq_true] at h
      exact ⟨l, m, rfl, hm, by simpa using h.1, h.2.1.1, h.2.1.2, h.2.2⟩

/-- **An operation read as not accessing a buffer.** `raceMode` is 0 only for a dispatch with a
line whose AIR facts are known, a known non-empty buffer id (`bid ≠ "\x00"` and `bid ≠ ""`),
where the buffer is no target of a stored pointer and every buffer and buffer-backed texture
binding of it is undeclared or unused. -/
theorem raceMode_zero {k : OpK} {u : Nat} {bid : String} (h : raceMode k u bid = 0) :
    ∃ l a m, k = .dispatch (some l) a ∧ modesOf l a = some m ∧ bid ≠ "\x00" ∧ bid ≠ "" ∧
      bid ∉ pointerTargets l a ∧
      (∀ i ∈ idx l bid, has m.declared i = false ∨ has m.unused i = true) ∧
      (∀ j ∈ texIdx l bid, m.texDeclared.contains j = false ∨ m.texUnused.contains j = true) := by
  cases k with
  | blit dst => simp [raceMode] at h
  | dispatch d a =>
    simp only [raceMode] at h
    split at h
    · rename_i hn
      cases d with
      | none => simp at hn
      | some l =>
        simp only [Option.map_some, Option.getD_some, noAccess, Bool.and_eq_true, Bool.not_eq_true',
          bne_iff_ne, ne_eq] at hn
        cases hm : modesOf l a with
        | none => simp [hm] at hn
        | some m =>
          simp only [hm, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hn
          refine ⟨l, a, m, rfl, hm, hn.1.1.1, hn.1.1.2, by simpa using hn.1.2, hn.2.1, hn.2.2⟩
    · omega

end AIRLean.HazardBind
