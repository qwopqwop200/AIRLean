import AIRLean.Sem.Monitor

/-!
# Soundness of the monitor's DEFINITE

A DEFINITE finding of the taint monitor (`Sem.Monitor`, run by the stage B finder `Sem.Finder`
and by `monitorcheck`) claims a fault that happens for every content of the bytes the recording
did not capture, every value the GPU returns for an approximate operation, and every content of
uninitialised, inactive-lane, stale or racing data. Three parts:

* **The run is the concrete run.** `mstep_o`: the evaluator outcome of a monitored step is
  `Eval.step`'s with the unit hook (`Eval.step_hook_irrelevant`: any hook), so the fault a
  finding reports happened in the concrete evaluator (`Sem.Concrete`) for the inputs the run
  used, the recorded bytes and the run's fill.
* **Every other run reaches it.** `bitsMon` is `TaintNIFull`'s monitor with the evaluator's
  scalar shadows (`Sh`) and their join, and `bitsView` its view: two runs agree where a shadow's
  bits are exact (`Sh.bitsExact`), which excludes poison-like values whose bits vary
  (`Kind.varies`) whatever their level. `ni_bits` is `TaintNIFull.ni` for it. The evaluator's
  rules refine it: `join_bitsExact` (joins and folds of joins), `scalarSh_refines_bits` (scalar
  arithmetic, comparisons, casts), `mulSh_bitsExact` (products), `freeze_refines_bits`, and
  `finding_definite_bits`: a DEFINITE access, division, `sdiv` overflow or `unreachable` rests
  on an untainted path and deciding shadows with exact bits, the conditions under which
  `TaintNIFull.mstep` flags the fault DEFINITE with `bitsMon` (the fault depending on the
  operands `Deps` names: a division by zero on the divisor).
* **Poison-like uses.** `TagAgree`: an untainted poison-like shadow means a poison-like value in
  both runs. Joins keep it (`join_tagAgree`), an approximate result promises nothing
  (`approx_tagAgree`), and a DEFINITE use (`Rules.badUseTier`) uses one in both runs
  (`badUse_tag`).

Proving `join_bitsExact`, `divOverflowTier_definite` and `approx_tagAgree` found three unsound
rules, fixed on 2026-12-14 in both engines: a `gep-oob` pointer moved by garbage
(`gepOob_join_uninit`), an `sdiv` overflow of a garbage dividend, and an approximate result of
garbage kept as untainted garbage (Lean only).
-/

namespace AIRLean.Sem.MonitorSound
open AIRLean.IR AIRLean.Sem AIRLean.Sem.Eval AIRLean.Sem.Shadow AIRLean.Sem.Rules
open AIRLean.Sem.Monitor

section Run
variable {σ : Type} (env : Env σ) (ops : Ops σ) (p : Prog) (mp : MProg)

theorem mpre_t (mf : MFn) (t : Thread) (m : σ) (ins : PI) (ts : TSh) (ms : MemShs) :
    (mpre env ops p mf t m ins ts ms).t = t := by
  unfold mpre; dsimp only; split <;> rfl

theorem mslow_o (ctl : Bool) (mf : MFn) (t : Thread) (m : σ) (ts : TSh) (ms : MemShs)
    (out : Array Finding) (ins : PI) :
    (mslow env ops p ctl mf t m ts ms out ins).o = step ops p (fun _ _ _ _ => ()) t m () := by
  unfold mslow
  cases ctl
  · dsimp only
    repeat' (first | rfl | split)
  · have ht := mpre_t env ops p mf t m ins ts ms
    generalize mpre env ops p mf t m ins ts ms = pre at ht ⊢
    obtain ⟨t', _, _, _, _, _, _, _, _, _⟩ := pre
    subst ht
    dsimp only
    repeat' (first | rfl | split)

theorem mfast_o (t : Thread) (m : σ) (ts : TSh) (ms : MemShs) (out : Array Finding) (ins : PI)
    (l : Lvl) : (mfast env ops p t m ts ms out ins l).o = step ops p (fun _ _ _ _ => ()) t m () := by
  unfold mfast; dsimp only
  repeat' (first | rfl | split)

theorem mstep_o (t : Thread) (m : σ) (ts : TSh) (ms : MemShs) (out : Array Finding) :
    (mstep env ops p mp t m ts ms out).o = step ops p (fun _ _ _ _ => ()) t m () ∨
      ((mp.fns[t.fn]?).getD none = none ∧ ∃ e, (mstep env ops p mp t m ts ms out).o = .stop e t m ()) := by
  unfold mstep; dsimp only
  split
  · next h => exact .inr ⟨h, _, rfl⟩
  · left
    split
    · exact mfast_o ..
    · split <;> exact mslow_o ..

end Run

/-! ## Bits that are the same in every run -/

theorem join_bitsExact {a b : Sh} (h : (a.join b).bitsExact = true) :
    a.bitsExact = true ∧ b.bitsExact = true := by
  obtain ⟨la, ba⟩ := a
  obtain ⟨lb, bb⟩ := b
  unfold Sh.join at h
  split at h
  · next h' =>
    simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at h'
    simp_all [Sh.bitsExact]
  · split at h
    · next h' =>
      simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at h'
      simp_all [Sh.bitsExact]
    · simp only [Sh.bitsExact, Bool.and_eq_true, beq_iff_eq] at h ⊢
      obtain ⟨hl, hb⟩ := h
      cases ba <;> cases bb <;>
        simp only [Option.all_some, Option.all_none, Bad.comb, Bool.and_eq_true,
          Bool.or_eq_false_iff, bne_eq_false_iff_eq, Option.map_some, Option.getD_some,
          Option.map_none, Option.getD_none, Bool.not_eq_eq_eq_not, Bool.not_true]
          at hl hb ⊢ <;>
        (cases la <;> cases lb <;> simp_all [Lvl.join])

theorem foldl_join_bitsExact (l : List Sh) (init : Sh)
    (h : (l.foldl Sh.join init).bitsExact = true) :
    init.bitsExact = true ∧ ∀ a ∈ l, a.bitsExact = true := by
  induction l generalizing init with
  | nil => simpa using h
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := ih _ h
    obtain ⟨h3, h4⟩ := join_bitsExact h1
    exact ⟨h3, by simp only [List.mem_cons, forall_eq_or_imp]; exact ⟨h4, h2⟩⟩

/-! ## The proof's monitor with the evaluator's scalar shadows -/

section Bits
open AIRLean.TaintNIFull
variable {V B K F : Type}

/-- The join of a list of shadows (`scalarSh` without its marks). -/
def joinAll (l : List Sh) : Sh := l.foldl Sh.join {}

theorem joinAll_bitsExact {l : List Sh} (h : (joinAll l).bitsExact = true) :
    ∀ a ∈ l, a.bitsExact = true := (foldl_join_bitsExact l {} h).2

/-- The operands a fault depends on: `dep k vs f` lists the operands of op `k` on `vs` whose
values decide the fault `f` (a division by zero: the divisor alone; `all`: every operand). -/
structure Deps (S : Sem V B K F) where
  dep : K → List V → F → List Nat
  sound : ∀ k vs ws f, S.sem k vs = .error f → vs.length = ws.length →
    (∀ i ∈ dep k vs f, vs[i]? = ws[i]?) → S.sem k ws = .error f

/-- Every operand decides every fault. -/
def Deps.all (S : Sem V B K F) : Deps S where
  dep _ vs _ := List.range vs.length
  sound := by
    intro k vs ws f h hl he
    have : vs = ws := List.ext_getElem? fun i => by
      by_cases hi : i < vs.length
      · exact he i (List.mem_range.2 hi)
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    rw [← this]; exact h

/-- The proof's monitor whose shadows are the evaluator's scalar shadows: a result is the join
of its operands' (or not exact when undetermined, `cls`), a fault is exact when the operands it
depends on have exact bits (`Sh.bitsExact`), memory bytes carry a shadow each. Unlike
`Rules.joinMon` it calls a value exact only when its bits are the same in every run: a
poison-like value of a kind whose bits vary (`Kind.varies`: uninitialised, inactive-lane, stale,
racing, undef) is not, whatever its level. -/
def bitsMon (S : Sem V B K F) (D : Deps S) (cls : K → Lvl) : Mon V B K Sh Sh where
  top := { lvl := .both }
  btop := { lvl := .both }
  exact := Sh.bitsExact
  rsh k shs vs := if det (S.sem k vs) then joinAll shs else (joinAll shs).join { lvl := cls k }
  fex k shs vs := match S.sem k vs with
    | .error f => (D.dep k vs f).all fun i => (shs[i]?.map Sh.bitsExact).getD false
    | .ok _ => false
  dsh _ bs := joinAll bs
  esh n s := List.replicate n s

/-- Two runs agree where the bits are exact. -/
def bagree {X : Type} (s : Sh) (v w : X) : Prop := s.bitsExact = true → v = w

theorem agrees_length {X Y : Type} {ag : X → Y → Y → Prop} :
    ∀ {xs : List X} {vs ws : List Y}, Agrees ag xs vs ws → vs.length = ws.length ∧ xs.length = vs.length
  | [], [], [], _ => ⟨rfl, rfl⟩
  | _ :: _, _ :: _, _ :: _, h => by
    obtain ⟨h1, h2⟩ := agrees_length h.2; simp [h1, h2]
  | [], _ :: _, _, h | [], [], _ :: _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => by
    simp [Agrees] at h

theorem agrees_get {X : Type} :
    ∀ {shs : List Sh} {vs ws : List X}, Agrees bagree shs vs ws →
      ∀ (i : Nat) (s : Sh), shs[i]? = some s → s.bitsExact = true → vs[i]? = ws[i]?
  | [], [], [], _, _, _, h, _ => by simp at h
  | x :: xs, v :: vs, w :: ws, ⟨h1, h2⟩, i, s, hs, he => by
    cases i with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hs ⊢; subst hs; rw [h1 he]
    | succ i => exact agrees_get h2 i s hs he
  | [], _ :: _, _, h, _, _, _, _ | [], [], _ :: _, h, _, _, _, _ | _ :: _, [], _, h, _, _, _, _
  | _ :: _, _ :: _, [], h, _, _, _, _ => by simp [Agrees] at h

theorem agrees_all {X : Type} {shs : List Sh} {vs ws : List X} (h : Agrees bagree shs vs ws)
    (he : ∀ a ∈ shs, a.bitsExact = true) : vs = ws := by
  obtain ⟨hl, hl'⟩ := agrees_length h
  refine List.ext_getElem? fun i => ?_
  by_cases hi : i < shs.length
  · exact agrees_get h i _ (List.getElem?_eq_getElem hi) (he _ (List.getElem_mem hi))
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

theorem agrees_replicate_b {X : Type} (s : Sh) :
    ∀ (n : Nat) (xs ys : List X), xs.length = n → ys.length = n → (s.bitsExact = true → xs = ys) →
      Agrees bagree (List.replicate n s) xs ys
  | 0, [], [], _, _, _ => trivial
  | n + 1, x :: xs, y :: ys, hx, hy, h =>
    ⟨fun e => by have := h e; simp at this; exact this.1,
     agrees_replicate_b s n xs ys (by simpa using hx) (by simpa using hy)
       (fun e => by have := h e; simp at this; exact this.2)⟩

/-- `bitsMon` is sound for every semantics: two runs may differ in generated bytes, in what the
GPU returns for approximate operations and undetermined results, and in every poison-like value
whose bits vary. -/
def bitsView (S : Sem V B K F) (hS : SemOK S) (D : Deps S) (cls : K → Lvl)
    (hcls : ∀ k, cls k ≠ .exact) : View S (bitsMon S D cls) where
  agree := bagree
  bagree := bagree
  agree_top := fun _ _ h => by cases h
  bagree_top := fun _ _ h => by cases h
  exact_eq := fun _ _ _ he h => h he
  res_sound := by
    intro k shs vs ws r₁ r₂ v w hA h₁ h₂ hv hw he
    simp only [bitsMon] at he
    split at he
    · next hd =>
      have hvw := agrees_all hA (joinAll_bitsExact he)
      subst hvw
      rw [h₁] at h₂; cases h₂
      rw [h₁] at hd
      rcases hv with rfl | rfl
      · rcases hw with h | h
        · cases h; rfl
        · cases h
      · simp [det] at hd
    · have := (join_bitsExact he).2
      simp [Sh.bitsExact, hcls k] at this
  fault_sound := by
    intro k shs vs ws f he hA h
    simp only [bitsMon, h, List.all_eq_true] at he
    refine D.sound k vs ws f h (agrees_length hA).1 fun i hi => ?_
    have := he i hi
    cases hs : shs[i]? with
    | none => simp [hs] at this
    | some s => exact agrees_get hA i s hs (by simpa [hs] using this)
  dsh_sound := by
    intro n bs bs₁ bs₂ hA he
    rw [agrees_all hA (joinAll_bitsExact he)]
  esh_sound := by
    intro n sh v w h
    exact agrees_replicate_b sh n _ _ (hS.enc_len n v) (hS.enc_len n w) (fun e => by rw [h e])

/-- `TaintNIFull.ni` for the evaluator's scalar shadows: a DEFINITE fault is reached (or a fault
before it) by every run that agrees on the registers and bytes whose bits are exact, whatever
its generated bytes, its approximate results and undetermined values (`orc₂`) and its garbage
(uninitialised, inactive-lane, stale or racing data, undef). -/
theorem ni_bits (S : Sem V B K F) (hS : SemOK S) (D : Deps S) (cls : K → Lvl)
    (hcls : ∀ k, cls k ≠ .exact) {P : Prog K} {T : Tabs} (hR : RootsOK S P T) (hC : RegionsOK P T)
    {orc₁ orc₂ : Nat → Nat → List V → V} {m : MCf V B Sh Sh} {b i : Nat} {f : Flt F V}
    (h₁ : MReach S (bitsMon S D cls) P T orc₁ m (b, i, f)) (hpc : m.pc = none) {s₂ : St V B}
    (hr : ∀ r, (m.τ.reg r).bitsExact = true → m.c.s.reg r = s₂.reg r)
    (hm : ∀ α o, (m.τ.mem α o).bitsExact = true → m.c.s.mem α o = s₂.mem α o)
    (hroot : RootInv S P T s₂) {r₂ : Res V B F} (h₂ : Reach S P orc₂ ⟨m.c.b, m.c.i, s₂⟩ r₂) :
    SameOrEarlierFault S (bitsMon S D cls) P T orc₁ m b i f r₂ :=
  ni (bitsView S hS D cls hcls) hS hR hC h₁ hpc ⟨hr, hm⟩ hroot h₂

/-! ### The evaluator's rules refine `bitsMon` -/

theorem not_bitsExact_of_varies {s : Sh} {b : Bad} (hb : s.bad = some b) (hv : b.kind.varies = true) :
    s.bitsExact = false := by
  simp [Sh.bitsExact, hb, hv]

/-- The rule fixed on 2026-12-14: an untainted `gep-oob` pointer moved by an uninitialised index
does not have exact bits (the index's garbage was dropped, and the oob access was DEFINITE). -/
theorem gepOob_join_uninit (l₁ l₂ : Nat) :
    (Sh.join { bad := some { kind := .gepOob, line := l₁ } }
      { bad := some { kind := .uninit, line := l₂ } }).bitsExact = false := rfl

theorem markNew1_bitsExact {line : Nat} {x : Sh} {v : Val} (h : (markNew1 line x v).bitsExact = true) :
    x.bitsExact = true := by
  unfold markNew1 at h
  split at h
  · next hb _ => simp_all [Sh.bitsExact]
  · exact h

theorem approx_not_bitsExact (s : Sh) : s.approx.bitsExact = false := by
  simp only [Sh.approx, Sh.bitsExact]; cases s.lvl <;> rfl

/-- Scalar integer and float operations, comparisons and casts (`scalarSh`, the evaluator's
`resSh` on scalars): the result has exact bits only when every operand has and the operation is
determined, so `bitsMon`'s result does too. `hdet`: the operations the semantics leaves
undetermined are the ones the evaluator marks approximate. -/
theorem scalarSh_refines_bits (S : Sem V B K F) (D : Deps S) (cls : K → Lvl) (k : K) (vs : List V)
    {line : Nat} {args : Array Sh} {res : Val} {ap : Bool}
    (hdet : det (S.sem k vs) = false → ap = true)
    (h : (scalarSh line args res ap).bitsExact = true) :
    ((bitsMon S D cls).rsh k args.toList vs).bitsExact = true := by
  unfold scalarSh at h
  have h := markNew1_bitsExact h
  cases ap
  · have hd : det (S.sem k vs) = true := by
      cases hc : det (S.sem k vs)
      · exact absurd (hdet hc) (by simp)
      · rfl
    simp only [Bool.false_eq_true, ite_false] at h
    simp only [bitsMon, hd, ite_true, joinAll]
    rwa [Array.foldl_toList]
  · simp [approx_not_bitsExact] at h

theorem join_of_bitsExact {a b : Sh} (ha : a.bitsExact = true) (hb : b.bitsExact = true) :
    (a.join b).bitsExact = true := by
  obtain ⟨la, ba⟩ := a
  obtain ⟨lb, bb⟩ := b
  simp only [Sh.bitsExact, Bool.and_eq_true, beq_iff_eq] at ha hb
  obtain ⟨rfl, ha⟩ := ha
  obtain ⟨rfl, hb⟩ := hb
  unfold Sh.join
  split
  · simp [Sh.bitsExact, ha]
  · split
    · simp [Sh.bitsExact, hb]
    · cases ba <;> cases bb <;>
        simp_all [Sh.bitsExact, Bad.comb, Lvl.join]

theorem joinAll_of_bitsExact {l : List Sh} (h : ∀ a ∈ l, a.bitsExact = true) :
    (joinAll l).bitsExact = true := by
  unfold joinAll
  suffices ∀ init : Sh, init.bitsExact = true → (l.foldl Sh.join init).bitsExact = true from
    this {} rfl
  induction l with
  | nil => intro init hi; exact hi
  | cons a l ih =>
    intro init hi
    simp only [List.mem_cons, forall_eq_or_imp] at h
    exact ih h.2 _ (join_of_bitsExact hi h.1)

/-- The evaluator's result shadow of a scalar operation on scalar operands (`resSh`: the shared
exact shadow, else `scalarSh`) refines `bitsMon`'s. -/
theorem resSh_refines_bits (S : Sem V B K F) (D : Deps S) (cls : K → Lvl) (k : K) (vs : List V)
    {line : Nat} {xs : Array Sh} {res : Val} {ap : Bool} {s : Sh}
    (hdet : det (S.sem k vs) = false → ap = true) (hs : isScalarVal res = true)
    (h : resSh line (xs.map .one) res ap = .one s) (he : s.bitsExact = true) :
    ((bitsMon S D cls).rsh k xs.toList vs).bitsExact = true := by
  have hd (hap : ap = false) : det (S.sem k vs) = true := by
    cases hc : det (S.sem k vs)
    · exact absurd (hdet hc) (by simp [hap])
    · rfl
  have hfast (hap : ap = false) (hc : ∀ (i : Nat) (_ : i < xs.size),
      xs[i].isExact = true ∧ xs[i].bad = none) :
      ((bitsMon S D cls).rsh k xs.toList vs).bitsExact = true := by
    simp only [bitsMon, hd hap, ite_true]
    refine joinAll_of_bitsExact fun a ha => ?_
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    have := hc i (by simpa using hi)
    simp only [Sh.isExact, beq_iff_eq] at this
    simp [Sh.bitsExact, this.1, this.2]
  have hslow (h' : scalarSh line xs res ap = s) :
      ((bitsMon S D cls).rsh k xs.toList vs).bitsExact = true := by
    subst h'; exact scalarSh_refines_bits S D cls k vs hdet he
  unfold resSh at h
  cases res <;> simp [Array.all_eq_true, Array.map_map, Function.comp_def, isScalarVal] at h hs
  all_goals first
    | exact hslow h
    | (split at h
       · next hc => exact hfast hc.1 hc.2
       · exact hslow (by simpa using h))

/-- `fmul`, `fma`, `fmuladd` (`mulSh`): garbage times an exact zero is not exact; otherwise the
operands' join. -/
theorem mulSh_bitsExact {x y : Sh} {xz yz : Bool} (h : (mulSh x y xz yz).bitsExact = true) :
    x.bitsExact = true ∧ y.bitsExact = true := by
  have key : ∀ (c₁ c₂ : Bool) (A B : Option Bad),
      (if c₁ then ({ lvl := .gen, bad := A } : Sh) else if c₂ then { lvl := .gen, bad := B }
        else x.join y).bitsExact = true → (x.join y).bitsExact = true := by
    intro c₁ c₂ A B; cases c₁ <;> cases c₂ <;> simp [Sh.bitsExact]
  exact join_bitsExact (key _ _ _ _ h)

/-- `fma`/`fmuladd` on scalars (`fmaSh`): the product's `mulSh` joined with the addend's. -/
theorem fmaSh_bitsExact {x y z s : Sh} {a b : Val} (h : fmaSh (.one x) (.one y) (.one z) a b = .one s)
    (he : s.bitsExact = true) : x.bitsExact = true ∧ y.bitsExact = true ∧ z.bitsExact = true := by
  unfold fmaSh at h
  split at h
  · cases h
  · simp only [Shd.one.injEq] at h
    subst h
    obtain ⟨h1, h2⟩ := join_bitsExact he
    exact ⟨(mulSh_bitsExact h1).1, (mulSh_bitsExact h1).2, h2⟩

/-- `freeze` of a scalar (`freezeSh`'s element rule): exact bits only for a value that is not
poison-like (garbage that `freeze` keeps varies), so `bitsMon` gives exact bits too when the
semantics leaves `freeze` undetermined only on poison-like values. -/
theorem freeze_refines_bits (S : Sem V B K F) (D : Deps S) (cls : K → Lvl) (k : K) (v : V)
    {x : Sh} (hdet : det (S.sem k [v]) = false → x.bad.isSome)
    (h : (match x.bad with
      | some b => if b.kind.keptByFreeze then x else { lvl := .both }
      | none => x : Sh).bitsExact = true) :
    ((bitsMon S D cls).rsh k [x] [v]).bitsExact = true := by
  have hx : x.bitsExact = true ∧ x.bad = none := by
    split at h
    · next b hb =>
      split at h
      · next hk =>
        have : b.kind.varies = true := by cases hb' : b.kind <;> simp_all [Kind.keptByFreeze, Kind.varies]
        simp [not_bitsExact_of_varies hb this] at h
      · simp [Sh.bitsExact] at h
    · next hb => exact ⟨h, hb⟩
  have hd : det (S.sem k [v]) = true := by
    cases hc : det (S.sem k [v])
    · have := hdet hc; simp [hx.2] at this
    · rfl
  simp only [bitsMon, hd, ite_true, joinAll, List.foldl]
  exact (by
    obtain ⟨hb, hn⟩ := hx
    unfold Sh.join
    simp [hn, Sh.bitsExact] at hb ⊢
    simp [hb])

/-! ### Tiers: a DEFINITE fault is one `bitsMon` flags -/

/-- What a DEFINITE fault of each kind rests on, in `bitsMon`'s terms: an untainted path and the
deciding shadows with exact bits (the conditions under which `TaintNIFull.mstep` flags the fault
DEFINITE with `bitsMon`: the address of an access, the operands a division fault depends on).
A poison-like value's use is decided by its presence, not its bits (`Rules.badUseTier`). -/
def BitsHolds : Basis → Prop
  | .access p a => p.high = false ∧ a.bitsExact = true
  | .div p d => p.high = false ∧ d.bitsExact = true
  | .divOverflow p a d => p.high = false ∧ a.bitsExact = true ∧ d.bitsExact = true
  | .unreachable p => p.high = false
  | .use p _ _ => p.high = false
  | .unknown => False

theorem holds_bits {b : Basis} (h : b.Holds) : BitsHolds b := by
  cases b with
  | access p a =>
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨h1, ?_⟩
    simp only [Sh.bitsExact, Sh.isExact] at h2 ⊢
    cases hb : a.bad with
    | none => simp [h2]
    | some x =>
      obtain ⟨hk, ht⟩ := h3 x hb
      simp [h2, hk, ht, Kind.varies]
  | div p d =>
    obtain ⟨h1, h2, h3⟩ := h
    exact ⟨h1, by simp_all [Sh.bitsExact, Sh.isExact]⟩
  | divOverflow p a d => exact h
  | unreachable p => exact h
  | use p s u => exact h.1
  | unknown => exact h

/-- Every DEFINITE finding of the monitor rests on an untainted path and deciding shadows whose
bits are the same in every run. -/
theorem finding_definite_bits (f : Finding) (h : f.tier = .definite) : BitsHolds f.basis :=
  holds_bits (f.sound h)

end Bits

/-! ## Poison-like values: present in both runs -/

section Tags
variable {X : Type} (tag : X → Option Kind)

/-- Two runs agree on whether values are poison-like, as far as shadow `s` says: an untainted
poison-like shadow means a poison-like value of its kind in both runs, a clean exact one a value
that is not poison-like in either. `tag` is the model's poison-like kind of a value. -/
def TagAgree (s : Sh) (v w : X) : Prop :=
  (∀ b, s.bad = some b → b.taint = false → tag v = some b.kind ∧ tag w = some b.kind) ∧
  (s.lvl = .exact → s.bad = none → tag v = none ∧ tag w = none)

/-- Joins (`Sh.join`, `opSh`, `scalarSh`) carry the agreement through any operation whose
result is poison-like of its first poison-like operand's kind. -/
theorem join_tagAgree (op : X → X → X) (hop : ∀ x y, tag (op x y) = (tag x).or (tag y))
    {a b : Sh} {va wa vb wb : X} (ha : TagAgree tag a va wa) (hb : TagAgree tag b vb wb) :
    TagAgree tag (a.join b) (op va vb) (op wa wb) := by
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  obtain ⟨la, ba⟩ := a
  obtain ⟨lb, bb⟩ := b
  simp only at ha1 ha2 hb1 hb2
  unfold Sh.join
  split
  · next h =>
    simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at h
    obtain ⟨⟨hl, hn⟩, -⟩ := h
    obtain ⟨hv, hw⟩ := hb2 hl hn
    refine ⟨fun x hx ht => ?_, fun hl' hn' => ?_⟩
    · obtain ⟨h1, h2⟩ := ha1 x hx ht; simp [hop, h1, h2]
    · obtain ⟨h1, h2⟩ := ha2 hl' hn'; simp [hop, h1, h2, hv, hw]
  · split
    · next h =>
      simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at h
      obtain ⟨⟨hl, hn⟩, -⟩ := h
      obtain ⟨hv, hw⟩ := ha2 hl hn
      refine ⟨fun x hx ht => ?_, fun hl' hn' => ?_⟩
      · obtain ⟨h1, h2⟩ := hb1 x hx ht; simp [hop, h1, h2, hv, hw]
      · obtain ⟨h1, h2⟩ := hb2 hl' hn'; simp [hop, h1, h2, hv, hw]
    · refine ⟨fun x hx ht => ?_, fun hl' hn' => ?_⟩
      · cases ba with
        | some y =>
          simp only [Option.some.injEq] at hx; subst hx
          simp only [Bad.comb, Bool.or_eq_false_iff] at ht
          obtain ⟨h1, h2⟩ := ha1 y rfl ht.1.1
          simp [hop, h1, h2, Bad.comb]
        | none =>
          cases bb with
          | some y =>
            simp only [Option.some.injEq] at hx; subst hx
            simp only [Bad.comb, Bool.or_eq_false_iff, bne_eq_false_iff_eq, Option.map_none,
              Option.getD_none, and_true] at ht
            obtain ⟨h1, h2⟩ := hb1 y rfl ht.1
            obtain ⟨h3, h4⟩ := ha2 ht.2 rfl
            simp [hop, h1, h2, h3, h4, Bad.comb]
          | none => simp at hx
      · cases ba <;> cases bb <;> simp at hn'
        obtain ⟨h1, h2⟩ := ha2 (by revert hl'; split <;> cases la <;> cases lb <;> simp [Lvl.join]) rfl
        obtain ⟨h3, h4⟩ := hb2 (by revert hl'; split <;> cases la <;> cases lb <;> simp [Lvl.join]) rfl
        simp [hop, h1, h2, h3, h4]

/-- An approximate result promises nothing about being poison-like (what the GPU returns for
garbage need not be garbage): it agrees with any values. It did not before 2026-12-14
(`Sh.approx` kept the poison-like value untainted). -/
theorem approx_tagAgree (s : Sh) (v w : X) : TagAgree tag s.approx v w := by
  refine ⟨fun b hb ht => ?_, fun hl _ => ?_⟩
  · simp only [Sh.approx, Option.map_eq_some_iff] at hb
    obtain ⟨x, _, rfl⟩ := hb
    cases ht
  · simp only [Sh.approx] at hl; cases h : s.lvl <;> simp [h, Lvl.join] at hl

/-- A DEFINITE use of a poison-like value (`Rules.badUseTier`) uses one in both runs, of the
kind reported. -/
theorem badUse_tag {p : Path} {s : Sh} {u : Use} {v w : X} (h : badUseTier p s u = some .definite)
    (ha : TagAgree tag s v w) : ∃ b, s.bad = some b ∧ tag v = some b.kind ∧ tag w = some b.kind := by
  obtain ⟨-, b, hb, ht, -⟩ := badUseTier_definite h
  exact ⟨b, hb, ha.1 b hb ht⟩

end Tags

end AIRLean.Sem.MonitorSound
