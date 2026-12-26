/-!
# What a dispatch's recorded bindings and its AIR say together (`AIRLean.HazardBind`)
-/

namespace AIRLean.HazardBind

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

structure Bind where
  index : Int
  bid : String
  offset : Nat := 0
  length : Nat := 0
  alloc : Option Nat := none
  gpu : Option Nat := none
  extent : Option (Int × Int) := none
  extentSrc : Option String := none
  stored : Bool := false
  unordered : Option (List Int) := none

structure Fixup where
  target : Option String
  inBuffer : Bool
  index : Option (Option Nat)

structure Line where
  kernel : String
  origin : String
  source : Bool
  buffers : List Bind
  resources : List Bind
  fixups : List Fixup
  value1 : Option Nat := none
  texBindings : List (Nat × String) := []

def has (l : List Nat) (i : Int) : Bool := decide (0 ≤ i) && l.contains i.toNat
def sub (s t : String) : Bool := (s.splitOn t).length > 1

def hasOtherUnsupported (origin : String) : Bool :=
  (origin.splitOn " ").any fun w => w.endsWith "(unsupported)" && w != "textures-bound(unsupported)"

def modesOf (d : Line) (a : Option Air) : Option Air := if hasOtherUnsupported d.origin then none else a

def skips (decl : Option (List Nat)) (f : Fixup) : Bool :=
  match decl with
  | some ds => f.inBuffer && match f.index with | some (some n) => !ds.contains n | some none => true | none => false
  | none => false

def targets (d : Line) (decl : Option (List Nat)) : List String :=
  let out := d.fixups.filterMap fun f => if skips decl f then none else f.target
  if !out.isEmpty || decl.isNone then out ++ d.resources.filterMap fun r => if r.bid.isEmpty then none else some r.bid
  else out

def pointerTargets (d : Line) (a : Option Air) : List String :=
  match modesOf d a with | some m => if m.forms then targets d (some m.declared) else [] | none => targets d none

def idx (d : Line) (bid : String) : List Int := (d.buffers.filter (·.bid == bid)).map (·.index)
def texIdx (d : Line) (bid : String) : List Nat := (d.texBindings.filter (·.2 == bid)).map (·.1)

private def directAccess (d : Line) (a : Option Air) (bid : String) (p : Air → Bool) : Bool :=
  !(pointerTargets d a).contains bid && match modesOf d a with | some m => p m | none => false

def onlyReads (d : Line) (a : Option Air) (bid : String) : Bool :=
  directAccess d a bid fun m =>
    (!(idx d bid).isEmpty || !(texIdx d bid).isEmpty) &&
    (idx d bid).all (fun i => has m.ro i || !has m.declared i) &&
    (texIdx d bid).all (fun j => m.texRo.contains j || !m.texDeclared.contains j)

def noAccess (d : Line) (a : Option Air) (bid : String) : Bool :=
  bid != "\x00" && bid != "" && directAccess d a bid fun m =>
    (idx d bid).all (fun i => !has m.declared i || has m.unused i) &&
    (texIdx d bid).all (fun j => !m.texDeclared.contains j || m.texUnused.contains j)

def trackedMayWrite (d : Option Line) (a : Option Air) (bid : String) : Bool :=
  match d with
  | none => true
  | some l => match modesOf l a with
    | none => true
    | some m =>
      ((idx l bid).isEmpty && (texIdx l bid).isEmpty) ||
      !(idx l bid).all (has m.declaredRo) || !(texIdx l bid).all m.texDeclaredRo.contains

def mayWrite (d : Option Line) (a : Option Air) (bid : String) : Bool :=
  match d with | none => true | some l => (pointerTargets l a).contains bid || trackedMayWrite (some l) a bid

inductive OpK where
  | dispatch (d : Option Line) (a : Option Air)
  | blit (dst : Option Nat)

private def opWith (f : Option Line → Option Air → String → Bool) (k : OpK) (u : Nat) (bid : String) : Bool :=
  match k with | .dispatch d a => f d a bid | .blit dst => dst == some u

def opTrackedMayWrite : OpK → Nat → String → Bool := opWith trackedMayWrite
def opMayWrite : OpK → Nat → String → Bool := opWith mayWrite

def raceMode (k : OpK) (u : Nat) (bid : String) : Nat :=
  match k with
  | .dispatch d a =>
    if (d.map (noAccess · a bid)).getD false then 0
    else 1 + 2 * (mayWrite d a bid).toNat + 4 * ((d.map (onlyReads · a bid)).getD false).toNat
  | .blit dst => 1 + 2 * (dst == some u).toNat

/-! ## MLX fence kernels -/

def fenceKernels : List String := ["fence_update", "fence_wait"]

def fenceOf (d : Line) (bufs : List (Nat × String)) : Option (Bool × Option Nat × Option Nat) :=
  if !fenceKernels.contains d.kernel then none else
  let us := match (d.buffers.find? (·.index == 0)).map (·.bid) with
    | some b => (bufs.filter (·.2 == b)).map (·.1) | none => []
  some (d.kernel == "fence_update", (match us with | [u] => some u | _ => none), d.value1)

theorem fence_complete (d : Line) (bufs : List (Nat × String)) (h : d.kernel ∈ fenceKernels) :
    (fenceOf d bufs).isSome := by simp [fenceOf, h]

/-! ## Outputs of an `mx.fast.metal_kernel` launch -/

structure Out where
  bid : String
  index : Int
  lo : Int
  hi : Int
  ty : Option String

def custom (d : Line) : Bool := d.kernel.startsWith "custom_kernel_" && d.source

def outRange (b : Bind) : Int × Int :=
  match b.extentSrc, b.extent with
  | some "kernel-arg", some e => e
  | _, _ => (b.offset, (b.alloc.filter (· != 0)).getD (b.offset + b.length))

def outsOf (m : Air) : List Bind → List Out → List Out
  | [], acc => acc.reverse
  | b :: bs, acc =>
    if has m.declared b.index && !has m.declaredRo b.index && !b.bid.isEmpty && !acc.any (·.bid == b.bid) then
      let (lo, hi) := outRange b
      outsOf m bs (⟨b.bid, b.index, lo, hi, m.types.lookup b.index.toNat⟩ :: acc)
    else outsOf m bs acc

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
  | [], _, _, h => .inl (by simpa [outsOf] using h)
  | b :: bs, acc, o, h => by
    simp only [outsOf] at h; split at h
    · rename_i hc
      rcases outsOf_spec m bs _ o h with h | ⟨b', hb, h⟩
      · rcases List.mem_cons.mp h with rfl | h
        · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
          exact .inr ⟨b, List.mem_cons_self, rfl, rfl, hc.1.1.1, hc.1.1.2, rfl⟩
        · exact .inl h
      · exact .inr ⟨b', List.mem_cons_of_mem _ hb, h⟩
    · exact (outsOf_spec m bs acc o h).imp_right fun ⟨b', hb, h⟩ => ⟨b', List.mem_cons_of_mem _ hb, h⟩

theorem outputs_spec {d : Line} {a : Option Air} {o : Out} (h : o ∈ outputs d a) :
    custom d = true ∧ ∃ m, modesOf d a = some m ∧ m.forms = false ∧
      (d.buffers.filter (·.bid == o.bid)).length ≤ 1 ∧
      d.texBindings.any (·.2 == o.bid) = false ∧
      ∃ b ∈ d.buffers, b.bid = o.bid ∧ b.index = o.index ∧ has m.declared b.index = true ∧
        has m.declaredRo b.index = false ∧ (o.lo, o.hi) = outRange b := by
  unfold outputs at h; split at h; · simp at h
  rename_i hc
  cases hm : modesOf d a with
  | none => simp [hm] at h
  | some m =>
    simp only [hm] at h; split at h; · simp at h
    split at h; · simp at h
    rename_i hf hany
    have ho : ¬ ((decide ((d.buffers.filter (·.bid == o.bid)).length > 1) || d.texBindings.any (·.2 == o.bid)) = true) :=
      fun hbad => hany (List.any_eq_true.mpr ⟨o, h, hbad⟩)
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt, Bool.not_eq_true] at ho
    exact ⟨by simpa using hc, m, rfl, by simpa using hf, ho.1, ho.2,
      (outsOf_spec m d.buffers [] o h).resolve_left (by simp)⟩

/-! ## Valid bytes of a GPU copy -/

def extentOf (b : Bind) : Option (Int × Int) :=
  b.gpu.map fun g => ((g : Int) - b.offset, (g : Int) - b.offset + max (b.alloc.getD 0) (b.offset + b.length))

def mayWriteBuffers (d : Line) (a : Option Air) : Option (List String) :=
  if sub d.origin "useHeap" || sub d.origin "textures-bound" then none else
  match modesOf d a with
  | none => none
  | some m => if m.forms then none else
    some ((d.buffers.filter fun b => has m.declared b.index && !has m.unused b.index && !has m.declaredRo b.index).map (·.bid))

def written : Option (Line × Option Air) → Option (List (Int × Int))
  | none => none
  | some (l, a) => do
    let bids ← mayWriteBuffers l a
    ((l.buffers ++ l.resources).filter (bids.contains ·.bid)).mapM extentOf

def cutOf (lo0 hi0 a0 : Int) : List (Int × Int) → Int
  | [] => hi0
  | (lo, hi) :: rs => if hi > lo0 && lo < hi0 && hi > a0 then min lo (cutOf lo0 hi0 a0 rs) else cutOf lo0 hi0 a0 rs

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
  | [], _, _, _, hx => by simp at hx
  | _ :: l, _, h, x, hx => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨r, hr, _, hl, rfl⟩ := h
    exact (List.mem_cons.mp hx).elim (fun h => h ▸ ⟨r, List.mem_cons_self, hr⟩)
      fun hx => (mapM_some hl x hx).imp fun _ ⟨h1, h2⟩ => ⟨List.mem_cons_of_mem _ h1, h2⟩

theorem cutOf_le (lo0 hi0 a0 : Int) : ∀ rs, cutOf lo0 hi0 a0 rs ≤ hi0
  | [] => Int.le_refl _
  | (_, _) :: rs => by simp only [cutOf]; have := cutOf_le lo0 hi0 a0 rs; split <;> omega

theorem cutOf_disjoint (lo0 hi0 a0 : Int) (hat : lo0 ≤ a0) :
    ∀ rs, ∀ r ∈ rs, r.2 ≤ a0 ∨ cutOf lo0 hi0 a0 rs ≤ r.1
  | [], _, h => by simp at h
  | (_, _) :: rs, r, h => by
    simp only [cutOf]
    rcases List.mem_cons.mp h with rfl | h
    · have hle := cutOf_le lo0 hi0 a0 rs; split <;> simp_all <;> omega
    · have := cutOf_disjoint lo0 hi0 a0 hat rs r h; split <;> omega

theorem untaint_disjoint {b : Bind} {peer : Int → Option (Line × Option Air)} {n : Int} {keep : Bool}
    (h : untaint b peer = some (n, keep)) :
    ∃ u lo0 hi0, b.unordered = some u ∧ extentOf b = some (lo0, hi0) ∧ ¬ (-1) ∈ u ∧ 0 < n ∧
      ∀ q ∈ u, ∃ rs, written (peer q) = some rs ∧ ∀ r ∈ rs,
        (r.2 ≤ lo0 + b.offset ∨ lo0 + b.offset + n ≤ r.1) ∧
        (keep = true → ¬ (r.1 < lo0 + b.offset ∧ r.2 > lo0)) := by
  unfold untaint at h; split at h
  · rename_i u lo0 hi0 hu he
    split at h; · simp at h
    rename_i hn1
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hn1
    split at h; · simp at h
    rename_i rs hrs; dsimp only at h
    split at h; · simp at h
    rename_i hc; simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    refine ⟨u, lo0, hi0, hu, he, by simpa using hn1.2, by omega, fun q hq => ?_⟩
    obtain ⟨r, hr, hrq⟩ := mapM_some hrs q hq
    refine ⟨r, hrq, fun x hx => ⟨?_, fun hk ⟨h1, h2⟩ => ?_⟩⟩
    · have := cutOf_disjoint lo0 hi0 (lo0 + b.offset) (by omega) rs.flatten x (List.mem_flatten.mpr ⟨r, hr, hx⟩); omega
    · simp at hk; have := hk r hr x.1 x.2 (by simpa using hx) h1; omega
  · simp at h

/-! ## May-write and no-access -/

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

theorem raceMode_zero {k : OpK} {u : Nat} {bid : String} (h : raceMode k u bid = 0) :
    ∃ l a m, k = .dispatch (some l) a ∧ modesOf l a = some m ∧ bid ≠ "\x00" ∧ bid ≠ "" ∧
      bid ∉ pointerTargets l a ∧
      (∀ i ∈ idx l bid, has m.declared i = false ∨ has m.unused i = true) ∧
      (∀ j ∈ texIdx l bid, m.texDeclared.contains j = false ∨ m.texUnused.contains j = true) := by
  cases k with
  | blit _ => simp [raceMode] at h
  | dispatch d a =>
    simp only [raceMode] at h; split at h
    · rename_i hn
      cases d with
      | none => simp at hn
      | some l =>
        simp only [Option.map_some, Option.getD_some, noAccess, directAccess, Bool.and_eq_true,
          Bool.not_eq_true', bne_iff_ne, ne_eq] at hn
        cases hm : modesOf l a with
        | none => simp [hm] at hn
        | some m =>
          simp only [hm, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hn
          obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := hn
          exact ⟨l, a, m, rfl, hm, h1, h2, by simpa using h3, h4, h5⟩
    · omega

end AIRLean.HazardBind
