import AIRLean.Sem.MonitorCore
import AIRLean.Sem.CollSh
import AIRLean.Check.GpuAddr

/-! Raw GPU addresses and `simdgroup_matrix` elements in the taint monitor. -/

namespace AIRLean.Sem.MonitorAddr
open AIRLean.IR AIRLean.Sem AIRLean.Sem.Eval AIRLean.Sem.Shadow AIRLean.Sem.Monitor

def isRaw : Val → Bool
  | .ptr _ q => q.alloc == 0 && (2 ^ 32 : Int) ≤ q.off && q.off < 2 ^ 48
  | _ => false

def addrOpnds : POp → Array Opnd
  | .load _ a _ | .store _ _ a _ | .atomicrmw _ _ _ a _ | .cmpxchg _ _ _ _ a _ _ => #[a]
  | .sync (.atomic name) _ as _ =>
    if name.startsWith "air.store.system_coherent." || name.startsWith "air.store.device_coherent." then as.extract 1 2
    else as.extract 0 (if hasSub name ".cmpxchg" then 2 else 1)
  | .ext _ _ as => as
  | _ => #[]

def gaSubst (ga : Array AIRLean.Check.GA) (op : POp) (t : Thread) : Thread × Array (Nat × Val) :=
  if ga.isEmpty then (t, #[]) else
  (addrOpnds op).foldl (fun (t, subs) o => match o with
    | .reg r =>
      let v := t.regs.getD r unset
      if !isRaw v then (t, subs) else
      let v' := AIRLean.Check.gaPtr ga v
      if isRaw v' then (t, subs) else ({ t with regs := t.regs.setIfInBounds r v' }, subs.push (r, v))
    | .const _ => (t, subs)) (t, #[])

def restore (subs : Array (Nat × Val)) (t : Thread) : Thread :=
  subs.foldl (fun t (r, v) => { t with regs := t.regs.setIfInBounds r v }) t

theorem gaSubst_ptr {ga : Array AIRLean.Check.GA} {as : AddrSpace} {a : Nat} {off : Int} {v : Val}
    (h : AIRLean.Check.gaPtr ga v = .ptr as ⟨a, off⟩) (ha : a ≠ 0) (hraw : isRaw v = true) :
    ∃ g ∈ ga, g.alloc = a ∧ g.space = as ∧ v = .ptr as ⟨0, g.lo + off⟩ := by
  rcases AIRLean.Check.gaPtr_raw h ha with hv | hv
  · subst hv; simp [isRaw, ha] at hraw
  · exact hv

def matAccess (L : Layout) (regs : Array Val) (lane : Nat) : POp → Option (Bool × Opnd × Ty × Nat × Ptr × Ptr)
  | .ext name ty args => do
    if !name.startsWith simdMatrix then none
    let store := hasSub name "_store"
    if !(store || hasSub name "_load") then none
    let pi := if store then 1 else 0
    let e ← if store then match fetch regs (args.getD 0 (.const unset)) with
        | .vec es => es[0]? >>= Group.leafTy | _ => none
      else match L.resolve ty with | .vec _ e => some (L.resolve e) | _ => none
    let esz ← (L.info e).toOption.map (·.size)
    let .ptr _ q := fetch regs (args.getD pi (.const unset)) | none
    let (d0, d1) ← (Group.matOffsets lane esz ((args.extract (pi + 1) args.size).map (fetch regs))).toOption
    some (store, args.getD pi (.const unset), e, esz, ⟨q.alloc, q.off + d0⟩, ⟨q.alloc, q.off + d1⟩)
  | _ => none

def cleanSh (x : Sh) : Bool := x.lvl == .exact && x.bad.isNone

def matAddrSh (sh : Array Shd) (as : Array Opnd) (eprForm : Bool) : Sh :=
  ((if eprForm then [0, 1, 2, 3] else [0, 2, 3]).map fun i => (shOf sh (as.getD i (.const unset))).summary).foldl CollSh.comb {}

theorem comb_clean {a b : Sh} (h : cleanSh (CollSh.comb a b) = true) :
    cleanSh a = true ∧ cleanSh b = true := by
  cases a with | mk la ba => cases b with | mk lb bb =>
    cases la <;> cases lb <;> cases ba <;> cases bb <;>
      simp_all [CollSh.comb, cleanSh, Sh.isExact, Sh.join, Lvl.join]

theorem matAddrSh_clean {xs : List Sh} {acc : Sh} (h : cleanSh (xs.foldl CollSh.comb acc) = true) :
    cleanSh acc = true ∧ ∀ x ∈ xs, cleanSh x = true := by
  induction xs generalizing acc with
  | nil => exact ⟨h, by simp⟩
  | cons x xs ih =>
    obtain ⟨h1, h2⟩ := ih h; obtain ⟨ha, hx⟩ := comb_clean h1
    exact ⟨ha, fun y hy => (List.mem_cons.1 hy).elim (· ▸ hx) (h2 y)⟩

def unknownSh (x : Sh) : Sh := { x with lvl := x.lvl.join .gen }

theorem unknownLvl_inexact (x : Sh) : (unknownSh x).isExact = false := by
  cases h : x.lvl <;> simp [unknownSh, Sh.isExact, Lvl.join, h]

end AIRLean.Sem.MonitorAddr
