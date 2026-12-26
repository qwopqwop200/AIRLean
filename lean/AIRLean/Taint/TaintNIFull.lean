import AIRLean.IR.CFG

/-!
# Noninterference of the hybrid taint monitor on a full instruction set

Termination-insensitive noninterference (`ni`) for the hybrid taint monitor on a CFG small-step
semantics parameterised by primitive operations (`Sem`), monitor shadows (`Mon`), and agreement
views (`View`).
-/

namespace AIRLean.TaintNIFull
open AIRLean.IR.CFG

/-! ## Programs -/

inductive Ins (K : Type) where
  | op (d : Nat) (k : K) (args : List Nat)
  | load (d a n : Nat)
  | store (a v n : Nat)

inductive Term (K : Type) where
  | br (t : Nat)
  | cond (c : Nat) (k : K) (ts : List Nat)
  | ret
  | unreachable

structure Blk (K : Type) where
  phis : List (Nat × List (Nat × Nat))
  body : List (Ins K)
  term : Term K

abbrev Prog (K : Type) := List (Blk K)

def Ins.def? {K : Type} : Ins K → Option Nat
  | .op d _ _ | .load d _ _ => some d
  | .store .. => none

def Ins.store? {K : Type} : Ins K → Option (Nat × Nat)
  | .store a _ n => some (a, n)
  | _ => none

def Term.succ {K : Type} : Term K → List Nat
  | .br t => [t]
  | .cond _ _ ts => ts
  | _ => []

def Term.exits {K : Type} : Term K → Bool
  | .ret => true
  | _ => false

variable {V B K F Sh BSh : Type}

def Prog.succ (P : Prog K) (x : Nat) : List Nat := (P[x]?).map (·.term.succ) |>.getD []
def Prog.exits (P : Prog K) (x : Nat) : Bool := (P[x]?).map (·.term.exits) |>.getD false

def Prog.bdefs (P : Prog K) (x : Nat) : List Nat :=
  (P[x]?).map (fun b => b.phis.map Prod.fst ++ b.body.filterMap Ins.def?) |>.getD []

def Prog.bstores (P : Prog K) (x : Nat) : List (Nat × Nat) :=
  (P[x]?).map (fun b => b.body.filterMap Ins.store?) |>.getD []

def Prog.phiDsts (P : Prog K) (x : Nat) : List Nat :=
  (P[x]?).map (fun b => b.phis.map Prod.fst) |>.getD []

def Prog.defs (P : Prog K) : List Nat := (List.range P.length).flatMap P.bdefs
def Prog.regionRegs (P : Prog K) (inR : Nat → Bool) : List Nat := ((List.range P.length).filter inR).flatMap P.bdefs
def Prog.regionStores (P : Prog K) (inR : Nat → Bool) : List (Nat × Nat) := ((List.range P.length).filter inR).flatMap P.bstores

/-! ## States and the plain semantics -/

structure St (V B : Type) where
  reg : Nat → V
  mem : Nat → Int → B

def St.setReg (s : St V B) (r : Nat) (v : V) : St V B :=
  { s with reg := fun x => if x = r then v else s.reg x }

def St.setMem (s : St V B) (α : Nat) (o : Int) (x : B) : St V B :=
  { s with mem := fun β p => if β = α ∧ p = o then x else s.mem β p }

def St.wr (s : St V B) (α : Nat) : Int → List B → St V B
  | _, [] => s
  | o, x :: xs => (s.setMem α o x).wr α (o + 1) xs

def St.rd (s : St V B) (α : Nat) : Int → Nat → List B
  | _, 0 => []
  | o, n + 1 => s.mem α o :: s.rd α (o + 1) n

def St.setRegs (s : St V B) : List (Nat × V) → St V B
  | [] => s
  | (r, v) :: xs => (s.setReg r v).setRegs xs

def St.fill (s : St V B) (p : Nat → Bool) (x : B) : St V B :=
  { s with mem := fun α o => if p α then x else s.mem α o }

structure Sem (V B K F : Type) where
  sem : K → List V → Except F (Option V)
  tsel : K → V → Except F Nat
  addr : V → Option (Nat × Int)
  size : Nat → Int
  enc : Nat → V → List B
  dec : Nat → List B → V
  stF : V → V → Option F
  prov : K → Option (List Nat)

def Sem.allocOf (S : Sem V B K F) (v : V) : Option Nat := (S.addr v).map Prod.fst

def Sem.access (S : Sem V B K F) (p : V) (n : Nat) : Option (Nat × Int) :=
  match S.addr p with
  | some (α, o) => if 0 ≤ o ∧ o + n ≤ S.size α then some (α, o) else none
  | none => none

inductive Flt (F V : Type) where
  | prim (f : F)
  | mem (p : V) (n : Nat) (w : Bool)
  | unreachable
  | bad

structure Cf (V B : Type) where
  b : Nat
  i : Nat
  s : St V B

inductive Res (V B F : Type) where
  | next (c : Cf V B)
  | done
  | fault (b i : Nat) (f : Flt F V)

def moves (b : Nat) : List (Nat × List (Nat × Nat)) → Option (List (Nat × Nat))
  | [] => some []
  | (d, inc) :: ps => (inc.lookup b).bind fun r => (moves b ps).map ((d, r) :: ·)

section Step
variable (S : Sem V B K F) (P : Prog K) (orc : Nat → Nat → List V → V)

def jump (c : Cf V B) (t : Nat) : Res V B F :=
  match P[t]? with
  | none => .fault c.b c.i .bad
  | some T => match moves c.b T.phis with
    | none => .fault c.b c.i .bad
    | some ms => .next ⟨t, 0, c.s.setRegs (ms.map fun m => (m.1, c.s.reg m.2))⟩

def step (c : Cf V B) : Res V B F :=
  match P[c.b]? with
  | none => .fault c.b c.i .bad
  | some bk => match bk.body[c.i]? with
    | some (.op d k args) =>
      match S.sem k (args.map c.s.reg) with
      | .error f => .fault c.b c.i (.prim f)
      | .ok r => .next ⟨c.b, c.i + 1, c.s.setReg d (r.getD (orc c.b c.i (args.map c.s.reg)))⟩
    | some (.load d a n) =>
      match S.access (c.s.reg a) n with
      | none => .fault c.b c.i (.mem (c.s.reg a) n false)
      | some (α, o) => .next ⟨c.b, c.i + 1, c.s.setReg d (S.dec n (c.s.rd α o n))⟩
    | some (.store a v n) =>
      match S.access (c.s.reg a) n with
      | none => .fault c.b c.i (.mem (c.s.reg a) n true)
      | some (α, o) => match S.stF (c.s.reg a) (c.s.reg v) with
        | some f => .fault c.b c.i (.prim f)
        | none => .next ⟨c.b, c.i + 1, c.s.wr α o (S.enc n (c.s.reg v))⟩
    | none => match bk.term with
      | .br t => jump P c t
      | .cond x k ts => match S.tsel k (c.s.reg x) with
        | .error f => .fault c.b c.i (.prim f)
        | .ok j => match ts[j]? with
          | none => .fault c.b c.i .bad
          | some t => jump P c t
      | .ret => .done
      | .unreachable => .fault c.b c.i .unreachable

inductive Reach : Cf V B → Res V B F → Prop
  | done {c} : step S P orc c = .done → Reach c .done
  | fault {c b i f} : step S P orc c = .fault b i f → Reach c (.fault b i f)
  | next {c c' r} : step S P orc c = .next c' → Reach c' r → Reach c r

end Step

/-! ## The monitor -/

structure Mon (V B K Sh BSh : Type) where
  top : Sh
  btop : BSh
  exact : Sh → Bool
  rsh : K → List Sh → List V → Sh
  fex : K → List Sh → List V → Bool
  dsh : Nat → List BSh → Sh
  esh : Nat → Sh → List BSh

structure Tabs where
  rg : Nat → (Nat → Bool) × Option Nat
  rt : Nat → Option (List Nat)

section Monitor
variable (S : Sem V B K F) (M : Mon V B K Sh BSh) (P : Prog K) (T : Tabs)

def rootsOf (r : Nat) : Option (List Nat) := if r ∈ P.defs then T.rt r else some [r]

def rootCover (τ : St Sh BSh) (s : St V B) (a α : Nat) : Bool :=
  match rootsOf P T a with
  | some Rs => if Rs.all (fun x => M.exact (τ.reg x)) then
      Rs.any (fun x => S.allocOf (s.reg x) == some α) else true
  | none => true

def cover (rr : List Nat) (τ : St Sh BSh) (s : St V B) (a n α : Nat) (o : Int) : Bool :=
  if !rr.contains a && M.exact (τ.reg a) then
    match S.addr (s.reg a) with
    | some (β, p) => β == α && decide (p ≤ o) && decide (o < p + n)
    | none => false
  else rootCover S M P T τ s a α

def regionTaint (τ : St Sh BSh) (s : St V B) (bb : Nat) : St Sh BSh :=
  let inR := (T.rg bb).1
  let rr := P.regionRegs inR
  let sts := P.regionStores inR
  { reg := fun r => if rr.contains r then M.top else τ.reg r
    mem := fun α o => if sts.any (fun x => cover S M P T rr τ s x.1 x.2 α o) then M.btop else τ.mem α o }

def addrTaint (τ : St Sh BSh) (s : St V B) (a : Nat) : St Sh BSh :=
  τ.fill (rootCover S M P T τ s a) M.btop

structure MCf (V B Sh BSh : Type) where
  c : Cf V B
  τ : St Sh BSh
  pc : Option (Option Nat)

inductive MRes (V B Sh BSh F : Type) where
  | next (m : MCf V B Sh BSh)
  | done
  | fault (b i : Nat) (f : Flt F V) (definite : Bool)

def mjump (m : MCf V B Sh BSh) (τ : St Sh BSh) (pc' : Option (Option Nat)) (t : Nat) :
    MRes V B Sh BSh F :=
  match P[t]? with
  | none => .fault m.c.b m.c.i .bad pc'.isNone
  | some X => match moves m.c.b X.phis with
    | none => .fault m.c.b m.c.i .bad pc'.isNone
    | some ms => .next
      { c := ⟨t, 0, m.c.s.setRegs (ms.map fun x => (x.1, m.c.s.reg x.2))⟩
        τ := τ.setRegs (ms.map fun x => (x.1, if pc'.isSome then M.top else τ.reg x.2))
        pc := if pc' = some (some t) then none else pc' }

variable (orc : Nat → Nat → List V → V)

def mstep (m : MCf V B Sh BSh) : MRes V B Sh BSh F :=
  let c := m.c; let s := c.s; let τ := m.τ; let hi := m.pc.isSome
  match P[c.b]? with
  | none => .fault c.b c.i .bad !hi
  | some bk => match bk.body[c.i]? with
    | some (.op d k args) =>
      let vs := args.map s.reg; let shs := args.map τ.reg
      match S.sem k vs with
      | .error f => .fault c.b c.i (.prim f) (!hi && M.fex k shs vs)
      | .ok r => .next ⟨⟨c.b, c.i + 1, s.setReg d (r.getD (orc c.b c.i vs))⟩,
          τ.setReg d (if hi then M.top else M.rsh k shs vs), m.pc⟩
    | some (.load d a n) =>
      match S.access (s.reg a) n with
      | none => .fault c.b c.i (.mem (s.reg a) n false) (!hi && M.exact (τ.reg a))
      | some (α, o) => .next ⟨⟨c.b, c.i + 1, s.setReg d (S.dec n (s.rd α o n))⟩,
          τ.setReg d (if hi || !M.exact (τ.reg a) then M.top else M.dsh n (τ.rd α o n)), m.pc⟩
    | some (.store a v n) =>
      match S.access (s.reg a) n with
      | none => .fault c.b c.i (.mem (s.reg a) n true) (!hi && M.exact (τ.reg a))
      | some (α, o) => match S.stF (s.reg a) (s.reg v) with
        | some f => .fault c.b c.i (.prim f) (!hi && M.exact (τ.reg a) && M.exact (τ.reg v))
        | none => .next ⟨⟨c.b, c.i + 1, s.wr α o (S.enc n (s.reg v))⟩,
            if hi then τ.wr α o (List.replicate n M.btop)
            else if M.exact (τ.reg a) then τ.wr α o (M.esh n (τ.reg v))
            else (addrTaint S M P T τ s a).wr α o (List.replicate n M.btop), m.pc⟩
    | none => match bk.term with
      | .br t => mjump M P m τ m.pc t
      | .cond x k ts => match S.tsel k (s.reg x) with
        | .error f => .fault c.b c.i (.prim f) (!hi && M.exact (τ.reg x))
        | .ok j => match ts[j]? with
          | none => .fault c.b c.i .bad (!hi && M.exact (τ.reg x))
          | some t => if hi || M.exact (τ.reg x) then mjump M P m τ m.pc t
            else mjump M P m (regionTaint S M P T τ s c.b) (some (T.rg c.b).2) t
      | .ret => .done
      | .unreachable => .fault c.b c.i .unreachable !hi

inductive MReach : MCf V B Sh BSh → (Nat × Nat × Flt F V) → Prop
  | here {m b i f} : mstep S M P T orc m = .fault b i f true → MReach m (b, i, f)
  | next {m m' r} : mstep S M P T orc m = .next m' → MReach m' r → MReach m r

end Monitor

/-! ## Hypotheses -/

def Agrees {X Y : Type} (ag : X → Y → Y → Prop) : List X → List Y → List Y → Prop
  | [], [], [] => True
  | x :: xs, v :: vs, w :: ws => ag x v w ∧ Agrees ag xs vs ws
  | _, _, _ => False

def OkV (r : Option V) (v : V) : Prop := r = some v ∨ r = none

structure View (S : Sem V B K F) (M : Mon V B K Sh BSh) where
  agree : Sh → V → V → Prop
  bagree : BSh → B → B → Prop
  agree_top : ∀ v w, agree M.top v w
  bagree_top : ∀ x y, bagree M.btop x y
  exact_eq : ∀ sh v w, M.exact sh = true → agree sh v w → v = w
  res_sound : ∀ k shs vs ws r₁ r₂ v w, Agrees agree shs vs ws → S.sem k vs = .ok r₁ →
    S.sem k ws = .ok r₂ → OkV r₁ v → OkV r₂ w → agree (M.rsh k shs vs) v w
  fault_sound : ∀ k shs vs ws f, M.fex k shs vs = true → Agrees agree shs vs ws →
    S.sem k vs = .error f → S.sem k ws = .error f
  dsh_sound : ∀ n bs bs₁ bs₂, Agrees bagree bs bs₁ bs₂ → agree (M.dsh n bs) (S.dec n bs₁) (S.dec n bs₂)
  esh_sound : ∀ n sh v w, agree sh v w → Agrees bagree (M.esh n sh) (S.enc n v) (S.enc n w)

structure SemOK (S : Sem V B K F) : Prop where
  enc_len : ∀ n v, (S.enc n v).length = n
  prov_sound : ∀ k is vs r, S.prov k = some is → S.sem k vs = .ok r →
    ∃ v, r = some v ∧ (S.allocOf v = none ∨ ∃ j ∈ is, ∃ x, vs[j]? = some x ∧ S.allocOf x = S.allocOf v)

structure RootsOK (S : Sem V B K F) (P : Prog K) (T : Tabs) : Prop where
  base : ∀ r Rs, T.rt r = some Rs → ∀ x ∈ Rs, x ∉ P.defs
  op : ∀ (b : Nat) (bk : Blk K) (i d : Nat) k args Rs, P[b]? = some bk → bk.body[i]? = some (Ins.op d k args) →
    rootsOf P T d = some Rs → ∃ is, S.prov k = some is ∧
      ∀ j ∈ is, ∃ a Ra, args[j]? = some a ∧ rootsOf P T a = some Ra ∧ ∀ x ∈ Ra, x ∈ Rs
  load : ∀ (b : Nat) (bk : Blk K) (i d a n : Nat), P[b]? = some bk → bk.body[i]? = some (Ins.load d a n) → rootsOf P T d = none
  phi : ∀ (b : Nat) (bk : Blk K) (d : Nat) (inc : List (Nat × Nat)) Rs, P[b]? = some bk → (d, inc) ∈ bk.phis → rootsOf P T d = some Rs →
    ∀ e ∈ inc, ∃ Ra, rootsOf P T e.2 = some Ra ∧ ∀ x ∈ Ra, x ∈ Rs

def RegionsOK (P : Prog K) (T : Tabs) : Prop :=
  ∀ bb, Closed P.succ P.exits bb (T.rg bb).1 (T.rg bb).2

def RootInv (S : Sem V B K F) (P : Prog K) (T : Tabs) (s : St V B) : Prop :=
  ∀ r Rs, rootsOf P T r = some Rs →
    S.allocOf (s.reg r) = none ∨ ∃ x ∈ Rs, S.allocOf (s.reg x) = S.allocOf (s.reg r)

def LowEq (ag : Sh → V → V → Prop) (bag : BSh → B → B → Prop) (τ : St Sh BSh)
    (s₁ s₂ : St V B) : Prop :=
  (∀ r, ag (τ.reg r) (s₁.reg r) (s₂.reg r)) ∧ ∀ α o, bag (τ.mem α o) (s₁.mem α o) (s₂.mem α o)

/-! ## State lemmas -/

section Lemmas
variable {ag : Sh → V → V → Prop} {bag : BSh → B → B → Prop}

theorem lowEq_setReg {τ : St Sh BSh} {s₁ s₂ : St V B} (hl : LowEq ag bag τ s₁ s₂) (r : Nat)
    {x : Sh} {v w : V} (h : ag x v w) : LowEq ag bag (τ.setReg r x) (s₁.setReg r v) (s₂.setReg r w) :=
  ⟨fun y => by simp only [St.setReg]; split <;> first | exact h | exact hl.1 y, hl.2⟩

theorem lowEq_setMem {τ : St Sh BSh} {s₁ s₂ : St V B} (hl : LowEq ag bag τ s₁ s₂) (α : Nat) (o : Int)
    {x : BSh} {v w : B} (h : bag x v w) : LowEq ag bag (τ.setMem α o x) (s₁.setMem α o v) (s₂.setMem α o w) :=
  ⟨hl.1, fun β p => by simp only [St.setMem]; split <;> first | exact h | exact hl.2 β p⟩

theorem lowEq_wr {α : Nat} : ∀ {xs : List BSh} {bs₁ bs₂ : List B} {o : Int} {τ : St Sh BSh} {s₁ s₂ : St V B},
    LowEq ag bag τ s₁ s₂ → Agrees bag xs bs₁ bs₂ →
    LowEq ag bag (τ.wr α o xs) (s₁.wr α o bs₁) (s₂.wr α o bs₂)
  | [], [], [], _, _, _, _, hl, _ => hl
  | _ :: _, _ :: _, _ :: _, _, _, _, _, hl, h => by simp only [St.wr]; exact lowEq_wr (lowEq_setMem hl _ _ h.1) h.2
  | [], _ :: _, _, _, _, _, _, _, h | [], [], _ :: _, _, _, _, _, _, h
  | _ :: _, [], _, _, _, _, _, _, h | _ :: _, _ :: _, [], _, _, _, _, _, h => h.elim

theorem agrees_rd {τ : St Sh BSh} {s₁ s₂ : St V B} (hl : LowEq ag bag τ s₁ s₂) (α : Nat) :
    ∀ n (o : Int), Agrees bag (τ.rd α o n) (s₁.rd α o n) (s₂.rd α o n)
  | 0, _ => trivial
  | n + 1, o => ⟨hl.2 α o, agrees_rd hl α n (o + 1)⟩

theorem agrees_map {τ : St Sh BSh} {s₁ s₂ : St V B} (hl : LowEq ag bag τ s₁ s₂) :
    ∀ args : List Nat, Agrees ag (args.map τ.reg) (args.map s₁.reg) (args.map s₂.reg)
  | [] => trivial
  | r :: rs => ⟨hl.1 r, agrees_map hl rs⟩

theorem lowEq_setRegs : ∀ (l : List (Nat × Sh × V × V)) {τ : St Sh BSh} {s₁ s₂ : St V B},
    LowEq ag bag τ s₁ s₂ → (∀ e ∈ l, ag e.2.1 e.2.2.1 e.2.2.2) →
    LowEq ag bag (τ.setRegs (l.map fun e => (e.1, e.2.1))) (s₁.setRegs (l.map fun e => (e.1, e.2.2.1)))
      (s₂.setRegs (l.map fun e => (e.1, e.2.2.2)))
  | [], _, _, _, hl, _ => hl
  | e :: l, _, _, _, hl, h =>
    lowEq_setRegs l (lowEq_setReg hl e.1 (h e (by simp))) (fun x hx => h x (by simp [hx]))

theorem setRegs_reg : ∀ (l : List (Nat × V)) (s : St V B) (r : Nat),
    (s.setRegs l).reg r = s.reg r ∨ (r, (s.setRegs l).reg r) ∈ l
  | [], _, _ => .inl rfl
  | (d, v) :: l, s, r => by
    simp only [St.setRegs]
    rcases setRegs_reg l (s.setReg d v) r with h | h
    · rw [h]; simp only [St.setReg]; split
      · exact .inr (by simp_all)
      · exact .inl rfl
    · exact .inr (List.mem_cons_of_mem _ h)

theorem setRegs_mem : ∀ (l : List (Nat × V)) (s : St V B), (s.setRegs l).mem = s.mem
  | [], _ => rfl
  | (_, _) :: l, s => by simp only [St.setRegs]; rw [setRegs_mem l]; rfl

theorem setRegs_const (x : V) : ∀ (l : List Nat) (s : St V B) (r : Nat), r ∈ l →
    (s.setRegs (l.map fun d => (d, x))).reg r = x
  | [], _, _, h => by simp at h
  | d :: l, s, r, h => by
    simp only [List.map_cons, St.setRegs]
    by_cases hr : r ∈ l
    · exact setRegs_const x l _ r hr
    · rcases setRegs_reg (l.map fun d => (d, x)) (s.setReg d x) r with h' | h'
      · rw [h']; simp [St.setReg, show r = d by simpa [hr] using h]
      · simp only [List.mem_map, Prod.mk.injEq] at h'; obtain ⟨_, ha, rfl, _⟩ := h'; exact absurd ha hr

theorem setRegs_out : ∀ (l : List (Nat × V)) (s : St V B) (r : Nat), r ∉ l.map Prod.fst →
    (s.setRegs l).reg r = s.reg r
  | [], _, _, _ => rfl
  | (_, _) :: l, s, r, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [St.setRegs]; rw [setRegs_out l _ r h.2]; simp [St.setReg, h.1]

theorem wr_reg (α : Nat) : ∀ (bs : List B) (o : Int) (s : St V B), (s.wr α o bs).reg = s.reg
  | [], _, _ => rfl
  | _ :: bs, _, _ => by simp only [St.wr]; rw [wr_reg α bs]; rfl

theorem wr_out (α : Nat) : ∀ (bs : List B) (o : Int) (s : St V B) (β : Nat) (p : Int),
    ¬ (β = α ∧ o ≤ p ∧ p < o + bs.length) → (s.wr α o bs).mem β p = s.mem β p
  | [], _, _, _, _, _ => rfl
  | _ :: bs, o, s, β, p, h => by
    simp only [St.wr]
    rw [wr_out α bs (o + 1) _ β p (fun ⟨h1, h2, h3⟩ => h ⟨h1, by omega, by simp at h3 ⊢; omega⟩)]
    simp only [St.setMem]; split
    · next h' => exact absurd ⟨h'.1, by omega, by simp; omega⟩ h
    · rfl

theorem wr_replicate (α : Nat) (x : BSh) : ∀ (n : Nat) (o : Int) (s : St Sh BSh) (β : Nat) (p : Int),
    (s.wr α o (List.replicate n x)).mem β p = x ∨
      ((s.wr α o (List.replicate n x)).mem β p = s.mem β p ∧ ¬ (β = α ∧ o ≤ p ∧ p < o + n))
  | 0, _, _, _, _ => .inr ⟨rfl, by omega⟩
  | n + 1, o, s, β, p => by
    simp only [List.replicate_succ, St.wr]
    rcases wr_replicate α x n (o + 1) _ β p with h | ⟨h, hn⟩
    · exact .inl h
    · rw [h]; simp only [St.setMem]; split
      · exact .inl rfl
      · next h' => exact .inr ⟨rfl, fun ⟨h1, h2, h3⟩ => if hp : p = o then h' ⟨h1, hp⟩ else hn ⟨h1, by omega, by omega⟩⟩

end Lemmas

/-! ## Inversion of the plain step -/

section Inversion
variable {S : Sem V B K F} {P : Prog K} {orc : Nat → Nat → List V → V}

theorem jump_next {c : Cf V B} {t : Nat} {c' : Cf V B} (h : jump (F := F) P c t = .next c') :
    ∃ X ms, P[t]? = some X ∧ moves c.b X.phis = some ms ∧
      c' = ⟨t, 0, c.s.setRegs (ms.map fun m => (m.1, c.s.reg m.2))⟩ := by
  unfold jump at h; repeat' (first | cases h | split at h)
  exact ⟨_, _, ‹_›, ‹_›, rfl⟩

theorem step_next {c c' : Cf V B} (h : step S P orc c = .next c') : ∃ bk, P[c.b]? = some bk ∧ (
    (∃ d k args r, bk.body[c.i]? = some (.op d k args) ∧ S.sem k (args.map c.s.reg) = .ok r ∧
      c' = ⟨c.b, c.i + 1, c.s.setReg d (r.getD (orc c.b c.i (args.map c.s.reg)))⟩) ∨
    (∃ d a n α o, bk.body[c.i]? = some (.load d a n) ∧ S.access (c.s.reg a) n = some (α, o) ∧
      c' = ⟨c.b, c.i + 1, c.s.setReg d (S.dec n (c.s.rd α o n))⟩) ∨
    (∃ a v n α o, bk.body[c.i]? = some (.store a v n) ∧ S.access (c.s.reg a) n = some (α, o) ∧
      c' = ⟨c.b, c.i + 1, c.s.wr α o (S.enc n (c.s.reg v))⟩) ∨
    (bk.body[c.i]? = none ∧ ∃ t ∈ bk.term.succ, jump (F := F) P c t = .next c')) := by
  unfold step at h; split at h
  · cases h
  · next bk hB =>
    refine ⟨bk, hB, ?_⟩; split at h
    · split at h <;> cases h; exact .inl ⟨_, _, _, _, ‹_›, ‹_›, rfl⟩
    · split at h <;> cases h; exact .inr (.inl ⟨_, _, _, _, _, ‹_›, ‹_›, rfl⟩)
    · split at h
      · cases h
      · split at h <;> cases h; exact .inr (.inr (.inl ⟨_, _, _, _, _, ‹_›, ‹_›, rfl⟩))
    · next hI =>
      refine .inr (.inr (.inr ⟨hI, ?_⟩)); split at h
      · next t ht => exact ⟨t, by simp [ht, Term.succ], h⟩
      · next x k ts ht =>
        repeat' (first | cases h | split at h)
        exact ⟨_, by simp [ht, Term.succ]; exact List.mem_of_getElem? ‹_›, h⟩
      · cases h
      · cases h

theorem jump_fault_loc {c : Cf V B} {t b i : Nat} {g : Flt F V}
    (h : jump (F := F) P c t = .fault b i g) : b = c.b ∧ i = c.i := by
  unfold jump at h; repeat' split at h
  all_goals (cases h; try exact ⟨rfl, rfl⟩)

theorem step_fault_loc {c : Cf V B} {b i : Nat} {g : Flt F V}
    (h : step S P orc c = .fault b i g) : b = c.b ∧ i = c.i := by
  unfold step at h; repeat' split at h
  all_goals first | exact jump_fault_loc h | (cases h; exact ⟨rfl, rfl⟩) | cases h

theorem reach_inv {c : Cf V B} {r : Res V B F} (h : Reach S P orc c r) :
    (step S P orc c = .done ∧ r = .done) ∨ (∃ b i f, step S P orc c = .fault b i f ∧ r = .fault b i f) ∨
    ∃ c', step S P orc c = .next c' ∧ Reach S P orc c' r := by
  cases h with
  | done h => exact .inl ⟨h, rfl⟩
  | fault h => exact .inr (.inl ⟨_, _, _, h, rfl⟩)
  | next h h' => exact .inr (.inr ⟨_, h, h'⟩)

end Inversion

/-! ## Definitions, regions and roots -/

section Static
variable {P : Prog K}

theorem lt_of_get {x : Nat} {bk : Blk K} (h : P[x]? = some bk) : x < P.length :=
  Nat.lt_of_not_le fun hx => by simp [List.getElem?_eq_none hx] at h

theorem mem_bdefs_op {x i d : Nat} {bk : Blk K} {ins : Ins K} (hB : P[x]? = some bk)
    (hI : bk.body[i]? = some ins) (hd : ins.def? = some d) : d ∈ P.bdefs x := by
  simp only [Prog.bdefs, hB, Option.map_some, Option.getD_some, List.mem_append, List.mem_filterMap]
  exact .inr ⟨ins, List.mem_of_getElem? hI, hd⟩

theorem mem_bdefs_phi {x : Nat} {bk : Blk K} {d : Nat} {inc : List (Nat × Nat)} (hB : P[x]? = some bk)
    (h : (d, inc) ∈ bk.phis) : d ∈ P.bdefs x := by
  simp only [Prog.bdefs, hB, Option.map_some, Option.getD_some, List.mem_append, List.mem_map]
  exact .inl ⟨_, h, rfl⟩

theorem mem_defs {x d : Nat} {bk : Blk K} (hB : P[x]? = some bk) (h : d ∈ P.bdefs x) : d ∈ P.defs := by
  simp only [Prog.defs, List.mem_flatMap, List.mem_range]; exact ⟨x, lt_of_get hB, h⟩

theorem mem_regionRegs {inR : Nat → Bool} {x d : Nat} {bk : Blk K} (hB : P[x]? = some bk)
    (hx : inR x = true) (h : d ∈ P.bdefs x) : d ∈ P.regionRegs inR := by
  simp only [Prog.regionRegs, List.mem_flatMap, List.mem_filter, List.mem_range]
  exact ⟨x, ⟨lt_of_get hB, hx⟩, h⟩

theorem regionRegs_defs {inR : Nat → Bool} {d : Nat} (h : d ∈ P.regionRegs inR) : d ∈ P.defs := by
  simp only [Prog.regionRegs, Prog.defs, List.mem_flatMap, List.mem_filter, List.mem_range] at h ⊢
  obtain ⟨x, ⟨hx, _⟩, hd⟩ := h; exact ⟨x, hx, hd⟩

theorem mem_regionStores {inR : Nat → Bool} {x i a v n : Nat} {bk : Blk K} (hB : P[x]? = some bk)
    (hx : inR x = true) (hI : bk.body[i]? = some (.store a v n)) : (a, n) ∈ P.regionStores inR := by
  simp only [Prog.regionStores, List.mem_flatMap, List.mem_filter, List.mem_range]
  exact ⟨x, ⟨lt_of_get hB, hx⟩, by simp only [Prog.bstores, hB, Option.map_some, Option.getD_some, List.mem_filterMap]; exact ⟨_, List.mem_of_getElem? hI, rfl⟩⟩

theorem succ_of {x : Nat} {bk : Blk K} (hB : P[x]? = some bk) : P.succ x = bk.term.succ := by
  simp [Prog.succ, hB]

theorem exits_of {x : Nat} {bk : Blk K} (hB : P[x]? = some bk) : P.exits x = bk.term.exits := by
  simp [Prog.exits, hB]

theorem lookup_mem {b r : Nat} : ∀ {inc : List (Nat × Nat)}, inc.lookup b = some r → (b, r) ∈ inc
  | [], h => by simp at h
  | (_, _) :: inc, h => by
    simp only [List.lookup] at h; split at h
    · cases h; simp_all
    · exact List.mem_cons_of_mem _ (lookup_mem h)

private theorem moves_cons_eq_some {b d : Nat} {inc : List (Nat × Nat)}
    {ps : List (Nat × List (Nat × Nat))} {ms : List (Nat × Nat)}
    (h : moves b ((d, inc) :: ps) = some ms) :
    ∃ r ms', inc.lookup b = some r ∧ moves b ps = some ms' ∧ ms = (d, r) :: ms' := by
  simp only [moves, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨r, hr, ms', hp, rfl⟩ := h; exact ⟨r, ms', hr, hp, rfl⟩

theorem moves_mem {b : Nat} : ∀ {phis : List (Nat × List (Nat × Nat))} {ms : List (Nat × Nat)},
    moves b phis = some ms → ∀ m ∈ ms, ∃ inc, (m.1, inc) ∈ phis ∧ (b, m.2) ∈ inc
  | [], _, h, _, hm => by simp [moves] at h; subst h; simp at hm
  | (_, inc) :: _, _, h, m, hm => by
    obtain ⟨_, _, hr, hp, rfl⟩ := moves_cons_eq_some h
    rcases List.mem_cons.1 hm with rfl | hm
    · exact ⟨inc, by simp, lookup_mem hr⟩
    · obtain ⟨inc', h1, h2⟩ := moves_mem hp m hm; exact ⟨inc', List.mem_cons_of_mem _ h1, h2⟩

theorem moves_fst {b : Nat} : ∀ {phis : List (Nat × List (Nat × Nat))} {ms : List (Nat × Nat)},
    moves b phis = some ms → ms.map Prod.fst = phis.map Prod.fst
  | [], _, h => by simp [moves] at h; subst h; rfl
  | (_, _) :: _, _, h => by obtain ⟨_, _, _, hp, rfl⟩ := moves_cons_eq_some h; simp [moves_fst hp]

private theorem moves_map_fst {b t : Nat} {X : Blk K} {ms : List (Nat × Nat)} {α : Type}
    (hX : P[t]? = some X) (hms : moves b X.phis = some ms) (f : Nat × Nat → α) :
    (ms.map fun m => (m.1, f m)).map Prod.fst = P.phiDsts t := by
  simp [Prog.phiDsts, hX, ← moves_fst hms, Function.comp_def]

end Static

/-! ## The root invariant holds along every plain run -/

section Roots
variable {S : Sem V B K F} {P : Prog K} {T : Tabs} {orc : Nat → Nat → List V → V}

theorem roots_undef (hR : RootsOK S P T) {a : Nat} {Rs : List Nat} (h : rootsOf P T a = some Rs) :
    ∀ x ∈ Rs, x ∉ P.defs := by
  unfold rootsOf at h; split at h
  · exact hR.base a Rs h
  · cases h; simp_all

theorem rootInv_setReg (hR : RootsOK S P T) {s : St V B} (hi : RootInv S P T s) {d : Nat} (hd : d ∈ P.defs)
    (v : V) (hv : ∀ Rs, rootsOf P T d = some Rs →
      S.allocOf v = none ∨ ∃ x ∈ Rs, S.allocOf (s.reg x) = S.allocOf v) :
    RootInv S P T (s.setReg d v) := by
  intro r Rs hr
  have hx : ∀ x ∈ Rs, (s.setReg d v).reg x = s.reg x := fun x hx => by
    simp only [St.setReg]; split
    · next h => subst h; exact absurd hd (roots_undef hR hr x hx)
    · rfl
  have hdisj : S.allocOf ((s.setReg d v).reg r) = none ∨
      ∃ x ∈ Rs, S.allocOf (s.reg x) = S.allocOf ((s.setReg d v).reg r) := by
    by_cases hrd : r = d
    · subst hrd; simpa [St.setReg] using hv Rs hr
    · simpa [St.setReg, hrd] using hi r Rs hr
  exact hdisj.imp id fun ⟨x, hxR, h⟩ => ⟨x, hxR, by rw [hx x hxR]; exact h⟩

theorem step_rootInv (hS : SemOK S) (hR : RootsOK S P T) {c c' : Cf V B} (hi : RootInv S P T c.s)
    (h : step S P orc c = .next c') : RootInv S P T c'.s := by
  obtain ⟨bk, hB, h⟩ := step_next h
  rcases h with ⟨d, k, args, r, hI, hr, rfl⟩ | ⟨d, a, n, α, o, hI, _, rfl⟩ |
    ⟨_, _, _, _, _, _, _, rfl⟩ | ⟨_, t, _, hj⟩
  · refine rootInv_setReg hR hi (mem_defs hB (mem_bdefs_op hB hI rfl)) _ fun Rs hRs => ?_
    obtain ⟨is, hp, hargs⟩ := hR.op _ _ _ _ _ _ _ hB hI hRs
    obtain ⟨v, rfl, hv⟩ := hS.prov_sound k is _ r hp hr
    rcases hv with hv | ⟨j, hj, x, hx, hxv⟩
    · exact .inl hv
    · obtain ⟨a, Ra, ha, hRa, hsub⟩ := hargs j hj
      have : x = c.s.reg a := by
        simp only [List.getElem?_map, ha, Option.map_some, Option.some.injEq] at hx; exact hx.symm
      subst this
      exact (hi a Ra hRa).imp (fun h0 => hxv ▸ h0) fun ⟨y, hy, hya⟩ => ⟨y, hsub y hy, hya.trans hxv⟩
  · refine rootInv_setReg hR hi (mem_defs hB (mem_bdefs_op hB hI rfl)) _ fun Rs hRs => ?_
    rw [hR.load _ _ _ _ _ _ hB hI] at hRs; cases hRs
  · intro r Rs hr; rw [wr_reg]; exact hi r Rs hr
  · obtain ⟨X, ms, hX, hms, rfl⟩ := jump_next hj
    intro r Rs hr
    have hx : ∀ x ∈ Rs, (c.s.setRegs (ms.map fun m => (m.1, c.s.reg m.2))).reg x = c.s.reg x :=
      fun x hx => setRegs_out _ _ _ fun hm => by
        rw [moves_map_fst hX hms] at hm
        simp only [Prog.phiDsts, hX, Option.map_some, Option.getD_some, List.mem_map] at hm
        obtain ⟨⟨_, inc⟩, hd, rfl⟩ := hm
        exact roots_undef hR hr _ hx (mem_defs hX (mem_bdefs_phi hX hd))
    rcases setRegs_reg (ms.map fun m => (m.1, c.s.reg m.2)) c.s r with h0 | h0
    · rw [h0]; exact (hi r Rs hr).imp id fun ⟨x, hxR, h1⟩ => ⟨x, hxR, by rw [hx x hxR]; exact h1⟩
    · obtain ⟨m, hm, he⟩ := List.mem_map.1 h0; simp only [Prod.mk.injEq] at he
      obtain ⟨inc, hinc, hsrc⟩ := moves_mem hms m hm; rw [he.1] at hinc
      obtain ⟨Ra, hRa, hsub⟩ := hR.phi _ _ _ _ _ hX hinc hr _ hsrc; rw [← he.2]
      exact (hi m.2 Ra hRa).imp id fun ⟨y, hy, h1⟩ => ⟨y, hsub y hy, by rw [hx y (hsub y hy)]; exact h1⟩

end Roots

/-! ## The other run inside a tainted region -/

section Region
variable {S : Sem V B K F} {M : Mon V B K Sh BSh} {P : Prog K} {T : Tabs}
  {orc : Nat → Nat → List V → V}

theorem access_addr {v : V} {n α : Nat} {o : Int} (h : S.access v n = some (α, o)) :
    S.addr v = some (α, o) := by
  unfold Sem.access at h; repeat' (split at h)
  all_goals first | (cases h; done) | (cases h; assumption)

theorem step_done {c : Cf V B} (h : step S P orc c = .done) : P.exits c.b = true := by
  unfold step jump at h; simp only [Prog.exits]
  repeat' split at h
  all_goals first | (cases h; done) | simp_all [Term.exits]

private theorem rootCover_of_gen (Vw : View S M) {τ : St Sh BSh} {s₁ s₂e s₂ : St V B}
    (hl : LowEq Vw.agree Vw.bagree τ s₁ s₂e) (hroot : RootInv S P T s₂) {a n α : Nat} {o : Int}
    (hacc : S.access (s₂.reg a) n = some (α, o))
    (hreg_eq : ∀ Rs, rootsOf P T a = some Rs → ∀ x ∈ Rs, s₂.reg x = s₂e.reg x) :
    rootCover S M P T τ s₁ a α = true := by
  have hA := access_addr hacc
  unfold rootCover; split
  · next Rs hRs =>
    split
    · next hall =>
      simp only [List.all_eq_true] at hall
      rcases hroot a Rs hRs with h0 | ⟨x, hx, hxa⟩
      · simp [Sem.allocOf, hA] at h0
      · have h1 := Vw.exact_eq _ _ _ (hall x hx) (hl.1 x)
        simp only [List.any_eq_true, beq_iff_eq]
        exact ⟨x, hx, by rw [h1, ← hreg_eq Rs hRs x hx, hxa]; simp [Sem.allocOf, hA]⟩
    · rfl
  · rfl

theorem store_cover (Vw : View S M) (hR : RootsOK S P T) {τ : St Sh BSh} {s₁ s₂e s₂ : St V B}
    {inR : Nat → Bool} (hl : LowEq Vw.agree Vw.bagree τ s₁ s₂e) (hroot : RootInv S P T s₂)
    (hfr : ∀ r, r ∈ P.regionRegs inR ∨ s₂.reg r = s₂e.reg r)
    {a n α : Nat} {o : Int} (hacc : S.access (s₂.reg a) n = some (α, o)) (p : Int)
    (hp : o ≤ p ∧ p < o + n) : cover S M P T (P.regionRegs inR) τ s₁ a n α p = true := by
  have hA := access_addr hacc
  by_cases hc : (!(P.regionRegs inR).contains a && M.exact (τ.reg a)) = true
  · simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hc
    have : S.addr (s₁.reg a) = some (α, o) := by
      rw [Vw.exact_eq _ _ _ hc.2 (hl.1 a), ← (hfr a).resolve_left hc.1]; exact hA
    simp [cover, hc.1, hc.2, this, hp.1, hp.2]
  · simp only [cover, hc, Bool.false_eq_true, ite_false]
    exact rootCover_of_gen Vw hl hroot hacc fun Rs hRs x hx =>
      (hfr x).resolve_left fun h => roots_undef hR hRs x hx (regionRegs_defs h)

theorem region_run (Vw : View S M) (hS : SemOK S) (hR : RootsOK S P T) {bb : Nat}
    {inR : Nat → Bool} {J : Option Nat} (hC : Closed P.succ P.exits bb inR J)
    {τ : St Sh BSh} {s₁ s₂e : St V B} (hl : LowEq Vw.agree Vw.bagree τ s₁ s₂e) :
    ∀ {c : Cf V B} {res : Res V B F}, Reach S P orc c res →
    (inR c.b = true ∨ (c.b = bb ∧ P.exits bb = false ∧ ∃ bk, P[bb]? = some bk ∧ bk.body[c.i]? = none)) →
    (∀ r, r ∈ P.regionRegs inR ∨ c.s.reg r = s₂e.reg r) →
    (∀ α o, (P.regionStores inR).any (fun x => cover S M P T (P.regionRegs inR) τ s₁ x.1 x.2 α o)
      = true ∨ c.s.mem α o = s₂e.mem α o) →
    RootInv S P T c.s →
    (∃ b i f, res = .fault b i f ∧ (b = bb ∨ inR b = true)) ∨ J = none ∨
    ∃ j s₂, J = some j ∧ Reach S P orc ⟨j, 0, s₂⟩ res ∧
      (∀ r, r ∈ P.regionRegs inR ∨ r ∈ P.phiDsts j ∨ s₂.reg r = s₂e.reg r) ∧
      (∀ α o, (P.regionStores inR).any (fun x => cover S M P T (P.regionRegs inR) τ s₁ x.1 x.2 α o)
        = true ∨ s₂.mem α o = s₂e.mem α o) ∧ RootInv S P T s₂ := by
  intro c res h
  induction h with
  | @done c hd =>
    intro hpos _ _ _; have hx := step_done hd
    rcases hpos with hin | ⟨hb, hex, _⟩
    · cases hJ : J with
      | none => exact .inr (.inl rfl)
      | some _ => have := (hC.2 c.b hin).2 (by simp [hJ]); simp [this] at hx
    · simp_all
  | @fault c _ _ g hst =>
    intro hpos _ _ _; obtain ⟨rfl, rfl⟩ := step_fault_loc hst
    exact .inl ⟨c.b, c.i, g, rfl, hpos.elim .inr (fun h => .inl h.1)⟩
  | @next c c' res hst _ ih =>
    intro hpos hreg hmem hroot
    have hroot' := step_rootInv hS hR hroot hst
    obtain ⟨bk, hB, hcase⟩ := step_next hst
    have hin : (∃ ins, bk.body[c.i]? = some ins) → inR c.b = true := by
      rintro ⟨_, hI⟩; rcases hpos with h | ⟨hb, _, _, hB', hI'⟩
      · exact h
      · simp_all
    have setDef : ∀ {ins : Ins K} {d : Nat} {v : V}, bk.body[c.i]? = some ins → ins.def? = some d →
        inR c.b = true ∧ ∀ y, y ∈ P.regionRegs inR ∨ (c.s.setReg d v).reg y = s₂e.reg y :=
      fun hI hd => let hx := hin ⟨_, hI⟩; ⟨hx, fun y => by
        simp only [St.setReg]; split
        · next h => subst h; exact .inl (mem_regionRegs hB hx (mem_bdefs_op hB hI hd))
        · exact hreg y⟩
    rcases hcase with ⟨d, _, _, _, hI, _, rfl⟩ | ⟨d, _, _, _, _, hI, _, rfl⟩ |
      ⟨a, v, n, α, o, hI, hacc, rfl⟩ | ⟨_, t, ht, hj⟩
    · obtain ⟨hx, hreg'⟩ := setDef hI rfl; exact ih (.inl hx) hreg' hmem hroot'
    · obtain ⟨hx, hreg'⟩ := setDef hI rfl; exact ih (.inl hx) hreg' hmem hroot'
    · have hx := hin ⟨_, hI⟩
      refine ih (.inl hx) (fun y => by rw [wr_reg]; exact hreg y) (fun β p => ?_) hroot'
      by_cases hw : β = α ∧ o ≤ p ∧ p < o + (S.enc n (c.s.reg v)).length
      · obtain ⟨rfl, hp⟩ := hw; rw [hS.enc_len] at hp
        exact .inl (List.any_eq_true.2 ⟨(a, n), mem_regionStores hB hx hI, store_cover Vw hR hl hroot hreg hacc p hp⟩)
      · rw [wr_out _ _ _ _ _ _ hw]; exact hmem β p
    · obtain ⟨X, ms, hX, hms, rfl⟩ := jump_next hj
      have htJ : inR t = true ∨ J = some t := by
        rcases hpos with h | ⟨hb, _, _⟩
        · exact (hC.2 c.b h).1 t (by rw [succ_of hB]; exact ht)
        · subst hb; exact hC.1 t (by rw [succ_of hB]; exact ht)
      have hregs : ∀ y, ((c.s.setRegs (ms.map fun m => (m.1, c.s.reg m.2))).reg y = c.s.reg y) ∨
          y ∈ P.phiDsts t := fun y =>
        (setRegs_reg _ c.s y).imp id fun h => by
          rw [← moves_map_fst hX hms (fun m => c.s.reg m.2)]
          exact List.mem_map.2 ⟨_, h, rfl⟩
      have hmem' : ∀ β p, (P.regionStores inR).any
          (fun x => cover S M P T (P.regionRegs inR) τ s₁ x.1 x.2 β p) = true ∨
          (c.s.setRegs (ms.map fun m => (m.1, c.s.reg m.2))).mem β p = s₂e.mem β p := by
        rw [setRegs_mem]; exact hmem
      by_cases hJ : J = some t
      · refine .inr (.inr ⟨t, _, hJ, ‹Reach S P orc _ res›, fun y => ?_, hmem', hroot'⟩)
        rcases hregs y with h | h
        · rw [h]; exact (hreg y).imp id .inr
        · exact .inr (.inl h)
      · have hint : inR t = true := htJ.resolve_right hJ
        refine ih (.inl hint) (fun y => ?_) hmem' hroot'
        rcases hregs y with h | h
        · rw [h]; exact hreg y
        · simp only [Prog.phiDsts, hX, Option.map_some, Option.getD_some, List.mem_map] at h
          obtain ⟨⟨_, _⟩, hd, rfl⟩ := h
          exact .inl (mem_regionRegs hX hint (mem_bdefs_phi hX hd))

end Region

/-! ## Monitored steps under path taint -/

def Grow (top : Sh) (btop : BSh) (τ : St Sh BSh) (s : St V B) (τ' : St Sh BSh) (s' : St V B) : Prop :=
  (∀ r, τ'.reg r = top ∨ (τ'.reg r = τ.reg r ∧ s'.reg r = s.reg r)) ∧
  ∀ α o, τ'.mem α o = btop ∨ (τ'.mem α o = τ.mem α o ∧ s'.mem α o = s.mem α o)

section High
variable {S : Sem V B K F} {M : Mon V B K Sh BSh} {P : Prog K} {T : Tabs}
  {orc : Nat → Nat → List V → V}

theorem grow_trans {top : Sh} {btop : BSh} {τ₀ τ₁ τ₂ : St Sh BSh} {s₀ s₁ s₂ : St V B}
    (h₁ : Grow top btop τ₀ s₀ τ₁ s₁) (h₂ : Grow top btop τ₁ s₁ τ₂ s₂) : Grow top btop τ₀ s₀ τ₂ s₂ := by
  have go : ∀ {α β} {t : α} {a b c : α} {x y z : β},
      (c = t ∨ c = b ∧ z = y) → (b = t ∨ b = a ∧ y = x) → (c = t ∨ c = a ∧ z = x) := by
    intro _ _ _ _ _ _ _ _ _ h g
    rcases h with h | ⟨h, h'⟩
    · exact .inl h
    · exact g.imp h.trans fun ⟨g, g'⟩ => ⟨h.trans g, h'.trans g'⟩
  exact ⟨fun r => go (h₂.1 r) (h₁.1 r), fun α o => go (h₂.2 α o) (h₁.2 α o)⟩

theorem grow_setReg (top : Sh) (btop : BSh) (τ : St Sh BSh) (s : St V B) (d : Nat) (v : V) :
    Grow top btop τ s (τ.setReg d top) (s.setReg d v) :=
  ⟨fun _ => by simp only [St.setReg]; split <;> first | exact .inl rfl | exact .inr ⟨rfl, rfl⟩,
   fun _ _ => .inr ⟨rfl, rfl⟩⟩

theorem grow_wr (top : Sh) (btop : BSh) (τ : St Sh BSh) (s : St V B) (α : Nat) (o : Int)
    (bs : List B) : Grow top btop τ s (τ.wr α o (List.replicate bs.length btop)) (s.wr α o bs) :=
  ⟨fun _ => .inr ⟨by rw [wr_reg], by rw [wr_reg]⟩, fun β p =>
    (wr_replicate α btop bs.length o τ β p).imp id fun ⟨h, hn⟩ => ⟨h, wr_out α bs o s β p hn⟩⟩

private theorem setRegs_map_const (top : Sh) (ms : List (Nat × Nat)) (τ : St Sh BSh) (r : Nat)
    (hr : r ∈ ms.map Prod.fst) : (τ.setRegs (ms.map fun x => (x.1, top))).reg r = top := by
  have : (ms.map fun x => (x.1, top)) = (ms.map Prod.fst).map fun d => (d, top) := by simp [Function.comp_def]
  rw [this]; exact setRegs_const top _ τ r hr

theorem grow_setRegs (top : Sh) (btop : BSh) (τ : St Sh BSh) (s : St V B) (ms : List (Nat × Nat)) :
    Grow top btop τ s (τ.setRegs (ms.map fun x => (x.1, top))) (s.setRegs (ms.map fun x => (x.1, s.reg x.2))) := by
  refine ⟨fun r => ?_, fun _ _ => .inr ⟨by rw [setRegs_mem], by rw [setRegs_mem]⟩⟩
  rcases setRegs_reg (ms.map fun x => (x.1, s.reg x.2)) s r with h | h
  · by_cases hr : r ∈ ms.map Prod.fst
    · exact .inl (setRegs_map_const top ms τ r hr)
    · exact .inr ⟨setRegs_out _ τ r (by simpa [Function.comp_def] using hr), h⟩
  · obtain ⟨m, hm, he⟩ := List.mem_map.1 h
    exact .inl (setRegs_map_const top ms τ r (List.mem_map.2 ⟨m, hm, (Prod.mk.inj he).1⟩))

theorem mjump_next {m : MCf V B Sh BSh} {τ : St Sh BSh} {pc' : Option (Option Nat)} {t : Nat}
    {m' : MCf V B Sh BSh} (h : mjump (F := F) M P m τ pc' t = .next m') :
    ∃ X ms, P[t]? = some X ∧ moves m.c.b X.phis = some ms ∧
      m' = { c := ⟨t, 0, m.c.s.setRegs (ms.map fun x => (x.1, m.c.s.reg x.2))⟩
             τ := τ.setRegs (ms.map fun x => (x.1, if pc'.isSome then M.top else τ.reg x.2))
             pc := if pc' = some (some t) then none else pc' } := by
  unfold mjump at h; repeat' (first | cases h | split at h)
  exact ⟨_, _, ‹_›, ‹_›, rfl⟩

theorem mjump_hi {m : MCf V B Sh BSh} {τ : St Sh BSh} {J : Option Nat} {t : Nat} {m' : MCf V B Sh BSh}
    (h : mjump (F := F) M P m τ (some J) t = .next m') :
    Grow M.top M.btop τ m.c.s m'.τ m'.c.s ∧
      (m'.pc = some J ∨ (m'.pc = none ∧ J = some m'.c.b ∧ m'.c.i = 0 ∧
        ∀ r ∈ P.phiDsts m'.c.b, m'.τ.reg r = M.top)) := by
  obtain ⟨X, ms, hX, hms, rfl⟩ := mjump_next h
  simp only [Option.isSome_some, ite_true]
  refine ⟨grow_setRegs _ _ τ m.c.s ms, ?_⟩
  by_cases hJ : J = some t
  · subst hJ
    refine .inr ⟨by simp, by simp, by simp, fun r hr => ?_⟩
    simp only [Prog.phiDsts, hX, Option.map_some, Option.getD_some, ← moves_fst hms] at hr
    exact setRegs_map_const M.top ms τ r hr
  · exact .inl (by simp [hJ])

theorem mstep_hi_flag {m : MCf V B Sh BSh} (hpc : m.pc.isSome = true) {b i : Nat} {f : Flt F V} :
    mstep S M P T orc m ≠ .fault b i f true := by
  intro h; unfold mstep mjump at h
  simp only [hpc, Bool.not_true, Bool.false_and] at h
  repeat' split at h
  all_goals first | (cases h; done) | simp_all

theorem mstep_hi (hS : SemOK S) {m m' : MCf V B Sh BSh} {J : Option Nat} (hpc : m.pc = some J)
    (h : mstep S M P T orc m = .next m') :
    Grow M.top M.btop m.τ m.c.s m'.τ m'.c.s ∧
      (m'.pc = some J ∨ (m'.pc = none ∧ J = some m'.c.b ∧ m'.c.i = 0 ∧
        ∀ r ∈ P.phiDsts m'.c.b, m'.τ.reg r = M.top)) := by
  unfold mstep at h
  simp only [hpc, Option.isSome_some, Bool.true_or, ite_true] at h
  repeat' split at h
  all_goals first
    | exact mjump_hi h
    | (cases h; exact ⟨grow_setReg _ _ _ _ _ _, .inl rfl⟩)
    | (cases h; exact ⟨by simpa [hS.enc_len] using grow_wr M.top M.btop m.τ m.c.s _ _ (S.enc _ _), .inl rfl⟩)
    | cases h

theorem no_definite_none (hS : SemOK S) {m : MCf V B Sh BSh} {r : Nat × Nat × Flt F V}
    (h : MReach S M P T orc m r) : m.pc ≠ some none := by
  induction h with
  | here h => intro hpc; exact mstep_hi_flag (by simp [hpc]) h
  | next h _ ih => intro hpc; rcases (mstep_hi hS hpc h).2 with h' | ⟨_, h', _⟩; exact ih h'; cases h'

end High

/-! ## Monitored steps with the path untainted -/

section Low
variable {S : Sem V B K F} {M : Mon V B K Sh BSh} {P : Prog K} {T : Tabs}
  {orc₁ orc₂ : Nat → Nat → List V → V}

theorem okV_getD (r : Option V) (x : V) : OkV r (r.getD x) := by cases r <;> simp [OkV]

theorem rootCover_of (Vw : View S M) {τ : St Sh BSh} {s₁ s₂ : St V B}
    (hl : LowEq Vw.agree Vw.bagree τ s₁ s₂) (hroot : RootInv S P T s₂) {a n α : Nat} {o : Int}
    (hacc : S.access (s₂.reg a) n = some (α, o)) : rootCover S M P T τ s₁ a α = true :=
  rootCover_of_gen Vw hl hroot hacc fun _ _ _ _ => rfl

theorem lowEq_regionTaint (Vw : View S M) {τ : St Sh BSh} {s₁ s₂ s : St V B} (bb : Nat)
    (hl : LowEq Vw.agree Vw.bagree τ s₁ s₂) :
    LowEq Vw.agree Vw.bagree (regionTaint S M P T τ s bb) s₁ s₂ :=
  ⟨fun r => by simp only [regionTaint]; split <;> first | exact Vw.agree_top _ _ | exact hl.1 r,
   fun α o => by simp only [regionTaint]; split <;> first | exact Vw.bagree_top _ _ | exact hl.2 α o⟩

theorem low_jump (Vw : View S M) {m m' : MCf V B Sh BSh} {s₂ : St V B} {t : Nat}
    (hl : LowEq Vw.agree Vw.bagree m.τ m.c.s s₂)
    (h : mjump (F := F) M P m m.τ none t = .next m') :
    m'.pc = none ∧ ∃ s₂', jump (F := F) P ⟨m.c.b, m.c.i, s₂⟩ t = .next ⟨m'.c.b, m'.c.i, s₂'⟩ ∧
      LowEq Vw.agree Vw.bagree m'.τ m'.c.s s₂' := by
  obtain ⟨X, ms, hX, hms, rfl⟩ := mjump_next h
  refine ⟨by simp, s₂.setRegs (ms.map fun x => (x.1, s₂.reg x.2)), by simp [jump, hX, hms], ?_⟩
  have := lowEq_setRegs (ms.map fun x => (x.1, m.τ.reg x.2, m.c.s.reg x.2, s₂.reg x.2)) hl
    fun e he => by obtain ⟨x, _, rfl⟩ := List.mem_map.1 he; exact hl.1 x.2
  simpa [List.map_map, Function.comp_def] using this

theorem low_jump_fault {m : MCf V B Sh BSh} {τ : St Sh BSh} {pc' : Option (Option Nat)} {t : Nat}
    {s₂ : St V B} {b i : Nat} {f : Flt F V} {d : Bool}
    (h : mjump M P m τ pc' t = .fault b i f d) :
    jump (F := F) P ⟨m.c.b, m.c.i, s₂⟩ t = .fault b i f ∧ d = pc'.isNone := by
  unfold mjump at h; repeat' split at h
  all_goals (cases h; try simp [jump, *])

theorem low_step (Vw : View S M) (hS : SemOK S) {m m' : MCf V B Sh BSh} (hpc : m.pc = none)
    {s₂ : St V B} (hl : LowEq Vw.agree Vw.bagree m.τ m.c.s s₂) (hroot : RootInv S P T s₂)
    (h : mstep S M P T orc₁ m = .next m') :
    (∃ b i g, step S P orc₂ ⟨m.c.b, m.c.i, s₂⟩ = .fault b i g) ∨
    (m'.pc = none ∧ ∃ s₂', step S P orc₂ ⟨m.c.b, m.c.i, s₂⟩ = .next ⟨m'.c.b, m'.c.i, s₂'⟩ ∧
      LowEq Vw.agree Vw.bagree m'.τ m'.c.s s₂') ∨
    (∃ bk x k ts t, P[m.c.b]? = some bk ∧ bk.body[m.c.i]? = none ∧ bk.term = .cond x k ts ∧
      t ∈ P.succ m.c.b ∧
      mjump (F := F) M P m (regionTaint S M P T m.τ m.c.s m.c.b) (some (T.rg m.c.b).2) t = .next m') := by
  have hex_eq := fun r hx => Vw.exact_eq _ _ _ hx (hl.1 r)
  unfold mstep at h
  simp only [hpc, Option.isSome_none, Bool.false_or, Bool.not_false, Bool.true_and] at h
  split at h
  · cases h
  · next bk hB =>
    split at h
    · next d k args hI =>
      split at h <;> cases h; next r₁ hr₁ =>
      cases hr₂ : S.sem k (args.map s₂.reg) with
      | error g => exact .inl ⟨_, _, _, by simp [step, hB, hI, hr₂] <;> exact ⟨rfl, rfl, rfl⟩⟩
      | ok r₂ =>
        refine .inr (.inl ⟨rfl, _, by simp [step, hB, hI, hr₂]; rfl, lowEq_setReg hl d ?_⟩)
        simpa using Vw.res_sound _ _ _ _ _ _ _ _ (agrees_map hl args) hr₁ hr₂ (okV_getD _ _) (okV_getD _ _)
    · next d a n hI =>
      split at h <;> cases h; next α o hA =>
      cases hA₂ : S.access (s₂.reg a) n with
      | none => exact .inl ⟨_, _, _, by simp [step, hB, hI, hA₂] <;> exact ⟨rfl, rfl, rfl⟩⟩
      | some p₂ =>
        refine .inr (.inl ⟨rfl, _, by simp [step, hB, hI, hA₂]; rfl, lowEq_setReg hl d ?_⟩)
        by_cases hx : M.exact (m.τ.reg a) = true
        · rw [hex_eq a hx, hA₂] at hA; cases hA; simpa [hx] using Vw.dsh_sound _ _ _ _ (agrees_rd hl α n o)
        · simp [Bool.eq_false_iff.mpr hx, Vw.agree_top]
    · next a v n hI =>
      split at h
      · cases h
      · next α o hA =>
        split at h <;> cases h
        cases hA₂ : S.access (s₂.reg a) n with
        | none => exact .inl ⟨_, _, _, by simp [step, hB, hI, hA₂] <;> exact ⟨rfl, rfl, rfl⟩⟩
        | some p₂ =>
          obtain ⟨α₂, o₂⟩ := p₂
          cases hF₂ : S.stF (s₂.reg a) (s₂.reg v) with
          | some g => exact .inl ⟨_, _, _, by simp [step, hB, hI, hA₂, hF₂] <;> exact ⟨rfl, rfl, rfl⟩⟩
          | none =>
            refine .inr (.inl ⟨rfl, _, by simp [step, hB, hI, hA₂, hF₂]; rfl, ?_⟩)
            simp only [Bool.false_eq_true, ite_false]
            by_cases hx : M.exact (m.τ.reg a) = true
            · rw [hex_eq a hx, hA₂] at hA; cases hA
              simpa [hx] using lowEq_wr hl (Vw.esh_sound _ _ _ _ (hl.1 v))
            · simp only [Bool.eq_false_iff.mpr hx, Bool.false_eq_true, ite_false]
              refine ⟨fun r => by simp only [wr_reg]; exact hl.1 r, fun β p => ?_⟩
              have hcov := rootCover_of Vw hl hroot hA₂
              rcases wr_replicate α M.btop n o (addrTaint S M P T m.τ m.c.s a) β p with h1 | ⟨h1, hn⟩
              · rw [h1]; exact Vw.bagree_top _ _
              · rw [h1, wr_out α _ o m.c.s β p (by rwa [hS.enc_len])]
                by_cases hw : β = α₂ ∧ o₂ ≤ p ∧ p < o₂ + (S.enc n (s₂.reg v)).length
                · obtain ⟨rfl, _⟩ := hw; simp [addrTaint, St.fill, hcov, Vw.bagree_top]
                · rw [wr_out α₂ _ o₂ s₂ β p hw]; simp only [addrTaint, St.fill]
                  split <;> first | exact Vw.bagree_top _ _ | exact hl.2 β p
    · next hI =>
      split at h
      · next t ht =>
        obtain ⟨hp, s₂', hj, hl'⟩ := low_jump Vw hl h
        exact .inr (.inl ⟨hp, s₂', by simp [step, hB, hI, ht, hj], hl'⟩)
      · next x k ts ht =>
        repeat' (first | cases h | split at h)
        · next hj _ t htj hx =>
          obtain ⟨hp, s₂', hjp, hl'⟩ := low_jump Vw hl h
          rw [hex_eq x hx] at hj
          exact .inr (.inl ⟨hp, s₂', by simp [step, hB, hI, ht, hj, htj, hjp], hl'⟩)
        · next t htj _ =>
          exact .inr (.inr ⟨bk, x, k, ts, t, hB, hI, ht,
            by rw [succ_of hB, ht]; exact List.mem_of_getElem? htj, h⟩)
      · cases h
      · cases h

theorem low_fault (Vw : View S M) {m : MCf V B Sh BSh} (hpc : m.pc = none) {s₂ : St V B}
    (hl : LowEq Vw.agree Vw.bagree m.τ m.c.s s₂) {b i : Nat} {f : Flt F V}
    (h : mstep S M P T orc₁ m = .fault b i f true) : step S P orc₂ ⟨m.c.b, m.c.i, s₂⟩ = .fault b i f := by
  have hex_eq := fun r hx => Vw.exact_eq _ _ _ hx (hl.1 r)
  unfold mstep at h
  simp only [hpc, Option.isSome_none, Bool.false_or, Bool.not_false, Bool.true_and] at h
  split at h
  · next hB => cases h; simp [step, hB]
  · next bk hB =>
    split at h
    · next d k args hI =>
      split at h
      · next g hg => obtain ⟨rfl, rfl, rfl, hex⟩ := MRes.fault.inj h; simp [step, hB, hI, Vw.fault_sound _ _ _ _ _ hex (agrees_map hl args) hg]
      · cases h
    · next d a n hI =>
      split at h
      · next hA => obtain ⟨rfl, rfl, rfl, hex⟩ := MRes.fault.inj h; rw [hex_eq a hex] at hA ⊢; simp [step, hB, hI, hA]
      · cases h
    · next a v n hI =>
      split at h
      · next hA => obtain ⟨rfl, rfl, rfl, hex⟩ := MRes.fault.inj h; rw [hex_eq a hex] at hA ⊢; simp [step, hB, hI, hA]
      · next α o hA =>
        split at h
        · next g hF =>
          obtain ⟨rfl, rfl, rfl, hex⟩ := MRes.fault.inj h; simp only [Bool.and_eq_true] at hex
          rw [hex_eq a hex.1] at hA hF; rw [hex_eq v hex.2] at hF; simp [step, hB, hI, hA, hF]
        · cases h
    · next hI =>
      split at h
      · next t ht => simp [step, hB, hI, ht, (low_jump_fault (s₂ := s₂) h).1]
      · next x k ts ht =>
        split at h
        · next g hg => obtain ⟨rfl, rfl, rfl, hex⟩ := MRes.fault.inj h; rw [hex_eq x hex] at hg; simp [step, hB, hI, ht, hg]
        · next j hj =>
          split at h
          · next htj => obtain ⟨rfl, rfl, rfl, hex⟩ := MRes.fault.inj h; rw [hex_eq x hex] at hj; simp [step, hB, hI, ht, hj, htj]
          · next t htj =>
            split at h
            · next hx => rw [hex_eq x hx] at hj; simp [step, hB, hI, ht, hj, htj, (low_jump_fault (s₂ := s₂) h).1]
            · have := (low_jump_fault (s₂ := s₂) h).2; simp at this
      · cases h
      · next ht => cases h; simp [step, hB, hI, ht]

end Low

/-! ## Noninterference -/

inductive SameOrEarlierFault (S : Sem V B K F) (M : Mon V B K Sh BSh) (P : Prog K) (T : Tabs)
    (orc₁ : Nat → Nat → List V → V) :
    MCf V B Sh BSh → Nat → Nat → Flt F V → Res V B F → Prop where
  | exact {m b i f} :
      SameOrEarlierFault S M P T orc₁ m b i f (.fault b i f)
  | atStep {m m' b i f g} :
      m.pc = none → mstep S M P T orc₁ m = .next m' → MReach S M P T orc₁ m' (b, i, f) →
      SameOrEarlierFault S M P T orc₁ m b i f (.fault m.c.b m.c.i g)
  | inRegion {m m' b i f b' i' g} :
      m.pc = none → mstep S M P T orc₁ m = .next m' → MReach S M P T orc₁ m' (b, i, f) →
      (b' = m.c.b ∨ (T.rg m.c.b).1 b' = true) →
      SameOrEarlierFault S M P T orc₁ m b i f (.fault b' i' g)
  | later {m m' b i f r₂} :
      mstep S M P T orc₁ m = .next m' →
      SameOrEarlierFault S M P T orc₁ m' b i f r₂ →
      SameOrEarlierFault S M P T orc₁ m b i f r₂

theorem SameOrEarlierFault.isFault {S : Sem V B K F} {M : Mon V B K Sh BSh} {P : Prog K} {T : Tabs}
    {orc₁ : Nat → Nat → List V → V} {m : MCf V B Sh BSh} {b i : Nat} {f : Flt F V}
    {r₂ : Res V B F} (h : SameOrEarlierFault S M P T orc₁ m b i f r₂) :
    ∃ b' i' g, r₂ = .fault b' i' g := by
  induction h with
  | later _ _ ih => exact ih
  | _ => exact ⟨_, _, _, rfl⟩

section NI
variable {S : Sem V B K F} {M : Mon V B K Sh BSh} {P : Prog K} {T : Tabs}
  {orc₁ orc₂ : Nat → Nat → List V → V}

theorem arrive {ag : Sh → V → V → Prop} {bag : BSh → B → B → Prop} {top : Sh} {btop : BSh}
    (htop : ∀ v w, ag top v w) (hbtop : ∀ x y, bag btop x y)
    {τe τ : St Sh BSh} {s₁e s₂e s₁ s₂ : St V B} {ex : List Nat}
    (hl : LowEq ag bag τe s₁e s₂e) (hg : Grow top btop τe s₁e τ s₁)
    (hr : ∀ r, τe.reg r = top ∨ r ∈ ex ∨ s₂.reg r = s₂e.reg r)
    (hm : ∀ α o, τe.mem α o = btop ∨ s₂.mem α o = s₂e.mem α o)
    (hphi : ∀ r ∈ ex, τ.reg r = top) : LowEq ag bag τ s₁ s₂ := by
  have go : ∀ {α β} {rel : α → β → β → Prop} {t a b : α} {x y z w : β},
      (∀ u v, rel t u v) → rel a x y → (b = t ∨ b = a ∧ z = x) → (a = t ∨ w = y) → rel b z w := by
    rintro _ _ _ _ _ _ _ _ _ _ ht h0 (rfl | ⟨rfl, rfl⟩) (rfl | rfl) <;> first | exact ht _ _ | exact h0
  refine ⟨fun r => ?_, fun α o => go hbtop (hl.2 α o) (hg.2 α o) (hm α o)⟩
  rcases hr r with h | h | h
  · exact go htop (hl.1 r) (hg.1 r) (.inl h)
  · rw [hphi r h]; exact htop _ _
  · exact go htop (hl.1 r) (hg.1 r) (.inr h)

def Rel (P : Prog K) (T : Tabs) (Vw : View S M) (m : MCf V B Sh BSh) (c₂ : Cf V B) : Prop :=
  (m.pc = none ∧ c₂.b = m.c.b ∧ c₂.i = m.c.i ∧ LowEq Vw.agree Vw.bagree m.τ m.c.s c₂.s ∧
    RootInv S P T c₂.s) ∨
  (∃ j τe s₁e s₂e, m.pc = some (some j) ∧ c₂.b = j ∧ c₂.i = 0 ∧
    LowEq Vw.agree Vw.bagree τe s₁e s₂e ∧ Grow M.top M.btop τe s₁e m.τ m.c.s ∧
    (∀ r, τe.reg r = M.top ∨ r ∈ P.phiDsts j ∨ c₂.s.reg r = s₂e.reg r) ∧
    (∀ α o, τe.mem α o = M.btop ∨ c₂.s.mem α o = s₂e.mem α o) ∧ RootInv S P T c₂.s)

theorem reach_fault {c : Cf V B} {r : Res V B F} {b i : Nat} {g : Flt F V}
    (h : Reach S P orc₂ c r) (hs : step S P orc₂ c = .fault b i g) : r = .fault b i g := by
  rcases reach_inv h with ⟨h', _⟩ | ⟨_, _, _, h', rfl⟩ | ⟨_, h', _⟩ <;> rw [hs] at h' <;> cases h'; rfl

theorem reach_next {c c' : Cf V B} {r : Res V B F} (h : Reach S P orc₂ c r)
    (hs : step S P orc₂ c = .next c') : Reach S P orc₂ c' r := by
  rcases reach_inv h with ⟨h', _⟩ | ⟨_, _, _, h', rfl⟩ | ⟨_, h', h''⟩ <;> rw [hs] at h' <;> cases h'; exact h''

private theorem rel_after_hi (Vw : View S M) {j : Nat} {τe : St Sh BSh} {s₁e s₂e s₂ : St V B}
    {m' : MCf V B Sh BSh}
    (hle : LowEq Vw.agree Vw.bagree τe s₁e s₂e)
    (hgrow : Grow M.top M.btop τe s₁e m'.τ m'.c.s)
    (hfr : ∀ r, τe.reg r = M.top ∨ r ∈ P.phiDsts j ∨ s₂.reg r = s₂e.reg r)
    (hfm : ∀ α o, τe.mem α o = M.btop ∨ s₂.mem α o = s₂e.mem α o)
    (hroot : RootInv S P T s₂)
    (hpc' : m'.pc = some (some j) ∨ (m'.pc = none ∧ some j = some m'.c.b ∧ m'.c.i = 0 ∧
      ∀ r ∈ P.phiDsts m'.c.b, m'.τ.reg r = M.top)) :
    Rel P T Vw m' ⟨j, 0, s₂⟩ := by
  rcases hpc' with hpc' | ⟨hpc', hjb, hi0, hphi⟩
  · exact .inr ⟨j, τe, s₁e, s₂e, hpc', rfl, rfl, hle, hgrow, hfr, hfm, hroot⟩
  · cases hjb; exact .inl ⟨hpc', rfl, hi0.symm, arrive Vw.agree_top Vw.bagree_top hle hgrow hfr hfm hphi, hroot⟩

theorem ni_rel (Vw : View S M) (hS : SemOK S) (hR : RootsOK S P T) (hC : RegionsOK P T)
    {m : MCf V B Sh BSh} {res : Nat × Nat × Flt F V} (h₁ : MReach S M P T orc₁ m res) :
    ∀ {c₂ : Cf V B} {r₂ : Res V B F}, Rel P T Vw m c₂ → Reach S P orc₂ c₂ r₂ →
      SameOrEarlierFault S M P T orc₁ m res.1 res.2.1 res.2.2 r₂ := by
  induction h₁ with
  | @here m b i f hm =>
    rintro ⟨b₂, i₂, s₂⟩ r₂ (⟨hpc, hb, hi, hl, _⟩ | ⟨_, _, _, _, hpc, _⟩) h₂
    · simp only at hb hi hl; subst hb hi; rw [reach_fault h₂ (low_fault Vw hpc hl hm)]; exact .exact
    · exact absurd hm (mstep_hi_flag (by simp [hpc]))
  | @next m m' res hm hr' ih =>
    rcases res with ⟨fb, fi, ff⟩
    rintro ⟨b₂, i₂, s₂⟩ r₂ (⟨hpc, hb, hi, hl, hroot⟩ | ⟨j, τe, s₁e, s₂e, hpc, hb, hi, hle, hg, hfr, hfm, hroot⟩) h₂
    · simp only at hb hi hl hroot; subst hb hi
      rcases low_step Vw hS hpc hl hroot hm with ⟨_, _, _, hs⟩ | ⟨hpc', s₂', hs, hl'⟩ |
        ⟨bk, _, _, _, _, hB, hI, hT, _, hj⟩
      · obtain ⟨rfl, rfl⟩ := step_fault_loc hs; rw [reach_fault h₂ hs]; exact .atStep hpc hm hr'
      · exact .later hm (ih (c₂ := ⟨m'.c.b, m'.c.i, s₂'⟩) (.inl ⟨hpc', rfl, rfl, hl', step_rootInv hS hR hroot hs⟩) (reach_next h₂ hs))
      · rcases region_run Vw hS hR (hC m.c.b) (τ := m.τ) (s₁ := m.c.s) hl h₂
            (.inr ⟨rfl, by rw [exits_of hB, hT]; rfl, bk, hB, hI⟩) (fun _ => .inr rfl) (fun _ _ => .inr rfl) hroot with
          ⟨_, _, _, hr₂, hloc⟩ | hJ | ⟨j, s₂J, hJ, h₂J, hfr, hfm, hrootJ⟩
        · rw [hr₂]; exact .inRegion hpc hm hr' hloc
        · exfalso; obtain ⟨_, _, _, _, rfl⟩ := mjump_next hj; exact no_definite_none hS hr' (by simp [hJ])
        · rw [hJ] at hj; obtain ⟨hgrow, hpc'⟩ := mjump_hi hj
          exact .later hm (ih (rel_after_hi Vw (lowEq_regionTaint Vw m.c.b hl) hgrow
            (fun r => (hfr r).imp (fun h => by simp [regionTaint, h]) id)
            (fun α o => (hfm α o).imp (fun h => by simp [regionTaint, h]) id) hrootJ hpc') h₂J)
    · simp only at hb hi hfr hfm hroot; subst hb hi
      obtain ⟨hgrow, hpc'⟩ := mstep_hi hS hpc hm
      exact .later hm (ih (rel_after_hi Vw hle (grow_trans hg hgrow) hfr hfm hroot hpc') h₂)

/-- **Noninterference of the hybrid monitor.** -/
theorem ni (Vw : View S M) (hS : SemOK S) (hR : RootsOK S P T) (hC : RegionsOK P T)
    {m : MCf V B Sh BSh} {b i : Nat} {f : Flt F V} (h₁ : MReach S M P T orc₁ m (b, i, f))
    (hpc : m.pc = none) {s₂ : St V B} (hl : LowEq Vw.agree Vw.bagree m.τ m.c.s s₂)
    (hroot : RootInv S P T s₂) {r₂ : Res V B F} (h₂ : Reach S P orc₂ ⟨m.c.b, m.c.i, s₂⟩ r₂) :
    SameOrEarlierFault S M P T orc₁ m b i f r₂ :=
  ni_rel Vw hS hR hC h₁ (c₂ := ⟨m.c.b, m.c.i, s₂⟩) (.inl ⟨hpc, rfl, rfl, hl, hroot⟩) h₂

end NI

end AIRLean.TaintNIFull
