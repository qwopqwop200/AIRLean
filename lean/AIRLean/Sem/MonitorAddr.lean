import AIRLean.Sem.MonitorCore
import AIRLean.Sem.CollSh
import AIRLean.Check.GpuAddr

/-!
# Raw GPU addresses and `simdgroup_matrix` elements in the taint monitor

What `MonitorCheck` (the taint monitor's run, docs/lean.md "Taint monitor and stage B finder") needs
to follow the recorded GPU addresses as the replay does (`Check/GpuAddr.lean`), to run
`simdgroup_matrix` loads and stores element by element with the interpreter's address shadow, and
to keep a product it does not compute tainted; with the theorems their soundness rests on
(`gaSubst_ptr`, `matAddrSh_clean`, `unknownLvl_inexact`).
-/

namespace AIRLean.Sem.MonitorAddr
open AIRLean.IR AIRLean.Sem AIRLean.Sem.Eval AIRLean.Sem.Shadow AIRLean.Sem.Monitor

/-! ## GPU addresses

A raw GPU address (a number the host stored without a pointer fixup, an 8-byte integer holder's
pointer, an integer made a pointer) inside the recorded `gpuAddress` range of a whole MTLBuffer
(the case's `gpu_addresses`, `Machine.ga_table`) is an access of that MTLBuffer's allocation at
`x - lo`, as the replay (`Check.gaPtr`, theorem `gaPtr_raw`) and the interpreter
(`Machine.translate_gpu_address`) take it. For the step that accesses memory through it the
register holds the pointer it maps to (`gaSubst`), so the access, its finding and its byte shadows
are those of that allocation; afterwards it holds the raw address again (`ptrtoint` of it stays the
GPU's value). One no range maps stays raw: `Mem.access` does not follow it, the run ends there. -/

/-- A raw GPU address (`Machine.is_raw_gpu_address`, `Finder.isRaw`): id 0 from `2^32` on. -/
def isRaw : Val → Bool
  | .ptr _ q => q.alloc == 0 && (2 ^ 32 : Int) ≤ q.off && q.off < 2 ^ 48
  | _ => false

/-- The operands `op` accesses memory through: a load's or store's address, an atomic's (and an
`air` compare-exchange's expected value's), a call's operands. -/
def addrOpnds : POp → Array Opnd
  | .load _ a _ | .store _ _ a _ | .atomicrmw _ _ _ a _ | .cmpxchg _ _ _ _ a _ _ => #[a]
  | .sync (.atomic name) _ as _ =>
    if name.startsWith "air.store.system_coherent." || name.startsWith "air.store.device_coherent." then
      as.extract 1 2
    else as.extract 0 (if hasSub name ".cmpxchg" then 2 else 1)
  | .ext _ _ as => as
  | _ => #[]

/-- Thread `t` with each raw GPU address `op` accesses memory through that `ga` maps replaced by
the pointer it maps to, and the replaced registers with their raw values (`restore`). -/
def gaSubst (ga : Array AIRLean.Check.GA) (op : POp) (t : Thread) : Thread × Array (Nat × Val) :=
  if ga.isEmpty then (t, #[]) else
  (addrOpnds op).foldl (fun (t, subs) o => match o with
    | .reg r =>
      let v := t.regs.getD r unset
      if !isRaw v then (t, subs) else
      let v' := AIRLean.Check.gaPtr ga v
      if isRaw v' then (t, subs) else ({ t with regs := t.regs.setIfInBounds r v' }, subs.push (r, v))
    | .const _ => (t, subs)) (t, #[])

/-- The registers `gaSubst` replaced, back to their raw addresses. -/
def restore (subs : Array (Nat × Val)) (t : Thread) : Thread :=
  subs.foldl (fun t (r, v) => { t with regs := t.regs.setIfInBounds r v }) t

/-- A pointer `gaSubst` puts in a register is one `Check.gaPtr` moved from a raw address inside a
range to that range's allocation, at the address less the range's start. -/
theorem gaSubst_ptr {ga : Array AIRLean.Check.GA} {as : AddrSpace} {a : Nat} {off : Int} {v : Val}
    (h : AIRLean.Check.gaPtr ga v = .ptr as ⟨a, off⟩) (ha : a ≠ 0) (hraw : isRaw v = true) :
    ∃ g ∈ ga, g.alloc = a ∧ g.space = as ∧ v = .ptr as ⟨0, g.lo + off⟩ := by
  rcases AIRLean.Check.gaPtr_raw h ha with hv | hv
  · subst hv; simp [isRaw, ha] at hraw
  · exact hv

/-! ## `simdgroup_matrix` loads, stores and products

Fills, loads and stores move exact elements (`Concrete.matrix`): a lane's two elements of a load
get the shadows of the bytes read, tainted by the address (`matAddrSh`: the pointer's, stride's or
elements per row's, origin's and transpose flag's shadows), the vector's other lanes undef; a store
writes the two elements' shadows (`intrinsics._simdgroup_matrix`, `Machine.load_slow`,
`store_slow`; `Finder.elemLoad`, `elemStore`). A product of `multiply_accumulate` is computed as the
replay computes it (`Combine.mma8`, the forward fma chain flushed on the exact value): with the
GPU's measurements (`--math`) its shadow is the join of the lanes' operands, exact when they are;
without them it is not computed (`mmaUnknown` in the replay): never exact (`unknownLvl_inexact`)
and the run's `unknown` is `simdgroup_matrix`. -/

/-- A `simdgroup_matrix_8x8_load` or `_store` of lane `lane`: whether it stores, its pointer
operand, element type and size, and the pointers to the lane's two elements (`Group.matOffsets`). -/
def matAccess (L : Layout) (regs : Array Val) (lane : Nat) : POp → Option (Bool × Opnd × Ty × Nat × Ptr × Ptr)
  | .ext name ty args => do
    if !name.startsWith simdMatrix then none
    let store := hasSub name "_store"
    if !(store || hasSub name "_load") then none
    let pi := if store then 1 else 0
    let e ← if store then match fetch regs (args.getD 0 (.const unset)) with
        | .vec es => es[0]? >>= Group.leafTy
        | _ => none
      else match L.resolve ty with
        | .vec _ e => some (L.resolve e)
        | _ => none
    let esz ← (L.info e).toOption.map (·.size)
    let .ptr _ q := fetch regs (args.getD pi (.const unset)) | none
    let (d0, d1) ← (Group.matOffsets lane esz ((args.extract (pi + 1) args.size).map (fetch regs))).toOption
    some (store, args.getD pi (.const unset), e, esz, ⟨q.alloc, q.off + d0⟩, ⟨q.alloc, q.off + d1⟩)
  | _ => none

/-- A shadow neither tainted nor poison-like. -/
def cleanSh (x : Sh) : Bool := x.lvl == .exact && x.bad.isNone

/-- The address shadow of a `simdgroup_matrix` access whose operands from the pointer on are
`as` (`(ptr, extent, stride, origin)` or `(ptr, elements_per_row, origin, transpose)`): the join
(`CollSh.comb`) of every operand's but the extent, which no address depends on (MEASURED,
docs/apple-gpu.md 4.17). -/
def matAddrSh (sh : Array Shd) (as : Array Opnd) (eprForm : Bool) : Sh :=
  let idx := if eprForm then [0, 1, 2, 3] else [0, 2, 3]
  (idx.map fun i => (shOf sh (as.getD i (.const unset))).summary).foldl CollSh.comb {}

theorem comb_clean {a b : Sh} (h : cleanSh (CollSh.comb a b) = true) :
    cleanSh a = true ∧ cleanSh b = true := by
  unfold CollSh.comb at h
  by_cases ha : (a.isExact && a.bad.isNone) = true
  · simp only [ha, ite_true] at h
    exact ⟨by simpa [cleanSh, Sh.isExact] using ha, h⟩
  · by_cases hb : (b.isExact && b.bad.isNone) = true
    · simp only [ha, hb, ite_true] at h
      exact absurd (by simpa [cleanSh, Sh.isExact] using h) ha
    · simp only [ha, hb, ite_false, Bool.false_eq_true] at h
      exfalso
      simp only [Sh.isExact, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none, not_and] at ha hb
      unfold Sh.join at h
      simp only [cleanSh, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at h
      split at h
      · rename_i hc; simp_all
      · split at h
        · rename_i _ hc; simp_all
        · obtain ⟨hl, hbad⟩ := h
          revert hl hbad
          cases hx : a.bad <;> cases hy : b.bad <;> simp_all <;>
            cases hal : a.lvl <;> cases hbl : b.lvl <;> simp_all [Lvl.join] <;> split <;> simp_all

/-- **The address of a `simdgroup_matrix` element is exact only when its pointer, stride (or
elements per row), origin and transpose flag are**: a clean `matAddrSh` has every one clean. -/
theorem matAddrSh_clean {xs : List Sh} {acc : Sh} (h : cleanSh (xs.foldl CollSh.comb acc) = true) :
    cleanSh acc = true ∧ ∀ x ∈ xs, cleanSh x = true := by
  induction xs generalizing acc with
  | nil => exact ⟨h, by simp⟩
  | cons x xs ih =>
    obtain ⟨h1, h2⟩ := ih h
    obtain ⟨ha, hx⟩ := comb_clean h1
    exact ⟨ha, fun y hy => by
      rcases List.mem_cons.1 hy with rfl | hy
      · exact hx
      · exact h2 y hy⟩

/-- A value not computed (a float SIMD reduction's, a product without the GPU's measurements):
its shadow's level joined with `gen`. -/
def unknownSh (x : Sh) : Sh := { x with lvl := x.lvl.join .gen }

theorem unknownLvl_inexact (x : Sh) : (unknownSh x).isExact = false := by
  cases h : x.lvl <;> simp [unknownSh, Sh.isExact, Lvl.join, h]

end AIRLean.Sem.MonitorAddr
