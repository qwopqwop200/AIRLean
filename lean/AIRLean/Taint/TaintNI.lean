/-!
# Noninterference of the hybrid taint monitor

Termination-insensitive noninterference (`ni`, `definite_fault_real`) and necessity of termination
(`needs_termination`) for the hybrid taint monitor on a structured address-fragment IR model.
-/

namespace AIRLean.TaintNI

inductive Expr where
  | const (v : Int)
  | reg (r : Nat)
  | bin (f : Int → Int → Int) (a b : Expr)
  | sel (c a b : Expr)

structure St where
  reg : Nat → Int
  mem : Nat → Int → Int

def St.setReg (s : St) (r : Nat) (v : Int) : St :=
  { s with reg := fun x => if x = r then v else s.reg x }

def St.setMem (s : St) (b : Nat) (o v : Int) : St :=
  { s with mem := fun x y => if x = b ∧ y = o then v else s.mem x y }

def Expr.eval (s : St) : Expr → Int
  | .const v => v
  | .reg r => s.reg r
  | .bin f a b => f (a.eval s) (b.eval s)
  | .sel c a b => if c.eval s ≠ 0 then a.eval s else b.eval s

def Expr.fv : Expr → List Nat
  | .const _ => []
  | .reg r => [r]
  | .bin _ a b => a.fv ++ b.fv
  | .sel c a b => c.fv ++ a.fv ++ b.fv

inductive Cmd where
  | skip
  | assign (r : Nat) (e : Expr)
  | load (l r b : Nat) (e : Expr)
  | store (l b : Nat) (e v : Expr)
  | check (l : Nat) (e : Expr)
  | seq (c d : Cmd)
  | ite (e : Expr) (c d : Cmd)
  | loop (e : Expr) (c : Cmd)

def Cmd.defs : Cmd → List Nat
  | .assign r _ | .load _ r _ _ => [r]
  | .seq c d | .ite _ c d => c.defs ++ d.defs
  | .loop _ c => c.defs
  | _ => []

def Cmd.stores : Cmd → List (Nat × Expr)
  | .store _ b e _ => [(b, e)]
  | .seq c d | .ite _ c d => c.stores ++ d.stores
  | .loop _ c => c.stores
  | _ => []

abbrev Ev := Nat × Int

variable (size : Nat → Int)

def Inb (b : Nat) (o : Int) : Prop := 0 ≤ o ∧ o < size b

inductive Exec : Cmd → St → St → List Ev → Prop
  | skip {s} : Exec .skip s s []
  | assign {r e s} : Exec (.assign r e) s (s.setReg r (e.eval s)) []
  | load_in {l r b e s} : Inb size b (e.eval s) →
      Exec (.load l r b e) s (s.setReg r (s.mem b (e.eval s))) []
  | load_out {l r b e s} : ¬ Inb size b (e.eval s) →
      Exec (.load l r b e) s (s.setReg r 0) [(l, e.eval s)]
  | store_in {l b e v s} : Inb size b (e.eval s) →
      Exec (.store l b e v) s (s.setMem b (e.eval s) (v.eval s)) []
  | store_out {l b e v s} : ¬ Inb size b (e.eval s) →
      Exec (.store l b e v) s s [(l, e.eval s)]
  | check_ok {l e s} : e.eval s = 0 → Exec (.check l e) s s []
  | check_fail {l e s} : e.eval s ≠ 0 → Exec (.check l e) s s [(l, e.eval s)]
  | seq {c d s s₁ s₂ t₁ t₂} : Exec c s s₁ t₁ → Exec d s₁ s₂ t₂ → Exec (.seq c d) s s₂ (t₁ ++ t₂)
  | ite_t {e c d s s' t} : e.eval s ≠ 0 → Exec c s s' t → Exec (.ite e c d) s s' t
  | ite_f {e c d s s' t} : e.eval s = 0 → Exec d s s' t → Exec (.ite e c d) s s' t
  | loop_t {e c s s₁ s₂ t₁ t₂} : e.eval s ≠ 0 → Exec c s s₁ t₁ → Exec (.loop e c) s₁ s₂ t₂ →
      Exec (.loop e c) s s₂ (t₁ ++ t₂)
  | loop_f {e c s} : e.eval s = 0 → Exec (.loop e c) s s []

structure Tn where
  reg : Nat → Bool
  mem : Nat → Int → Bool

def Tn.setReg (τ : Tn) (r : Nat) (x : Bool) : Tn :=
  { τ with reg := fun y => if y = r then x else τ.reg y }

def Tn.setMem (τ : Tn) (b : Nat) (o : Int) (x : Bool) : Tn :=
  { τ with mem := fun y p => if y = b ∧ p = o then x else τ.mem y p }

def Tn.taintAlloc (τ : Tn) (b : Nat) : Tn :=
  { τ with mem := fun y p => y == b || τ.mem y p }

def Expr.taint (τ : Tn) (s : St) : Expr → Bool
  | .const _ => false
  | .reg r => τ.reg r
  | .bin _ a b => a.taint τ s || b.taint τ s
  | .sel c a b => c.taint τ s || (if c.eval s ≠ 0 then a.taint τ s else b.taint τ s)

def exact (c : Cmd) (τ : Tn) (s : St) (e : Expr) : Bool :=
  e.fv.all (fun r => !c.defs.contains r) && !e.taint τ s

def region (c : Cmd) (s : St) (τ : Tn) : Tn where
  reg r := τ.reg r || c.defs.contains r
  mem b o := τ.mem b o ||
    c.stores.any (fun x => x.1 == b && (!exact c τ s x.2 || x.2.eval s == o))

inductive MExec : Cmd → St → Tn → Bool → St → Tn → List (Ev × Bool) → Prop
  | skip {s τ pc} : MExec .skip s τ pc s τ []
  | assign {r e s τ pc} :
      MExec (.assign r e) s τ pc (s.setReg r (e.eval s)) (τ.setReg r (e.taint τ s || pc)) []
  | load_in {l r b e s τ pc} : Inb size b (e.eval s) →
      MExec (.load l r b e) s τ pc (s.setReg r (s.mem b (e.eval s)))
        (τ.setReg r (e.taint τ s || τ.mem b (e.eval s) || pc)) []
  | load_out {l r b e s τ pc} : ¬ Inb size b (e.eval s) →
      MExec (.load l r b e) s τ pc (s.setReg r 0) (τ.setReg r (e.taint τ s || pc))
        [((l, e.eval s), !(e.taint τ s || pc))]
  | store_in {l b e v s τ pc} : Inb size b (e.eval s) →
      MExec (.store l b e v) s τ pc (s.setMem b (e.eval s) (v.eval s))
        ((if e.taint τ s && !pc then τ.taintAlloc b else τ).setMem b (e.eval s)
          (v.taint τ s || e.taint τ s || pc)) []
  | store_out {l b e v s τ pc} : ¬ Inb size b (e.eval s) →
      MExec (.store l b e v) s τ pc s (if e.taint τ s && !pc then τ.taintAlloc b else τ)
        [((l, e.eval s), !(e.taint τ s || pc))]
  | check_ok {l e s τ pc} : e.eval s = 0 → MExec (.check l e) s τ pc s τ []
  | check_fail {l e s τ pc} : e.eval s ≠ 0 →
      MExec (.check l e) s τ pc s τ [((l, e.eval s), !(e.taint τ s || pc))]
  | seq {c d s s₁ s₂ τ τ₁ τ₂ pc t₁ t₂} : MExec c s τ pc s₁ τ₁ t₁ → MExec d s₁ τ₁ pc s₂ τ₂ t₂ →
      MExec (.seq c d) s τ pc s₂ τ₂ (t₁ ++ t₂)
  | ite_t {e c d s s' τ τ' pc t} : (e.taint τ s = false ∨ pc = true) → e.eval s ≠ 0 →
      MExec c s τ pc s' τ' t → MExec (.ite e c d) s τ pc s' τ' t
  | ite_f {e c d s s' τ τ' pc t} : (e.taint τ s = false ∨ pc = true) → e.eval s = 0 →
      MExec d s τ pc s' τ' t → MExec (.ite e c d) s τ pc s' τ' t
  | ite_taint {e c d s s' τ τ' t} : e.taint τ s = true →
      MExec (.ite e c d) s (region (.ite e c d) s τ) true s' τ' t →
      MExec (.ite e c d) s τ false s' τ' t
  | loop_t {e c s s₁ s₂ τ τ₁ τ₂ pc t₁ t₂} : (e.taint τ s = false ∨ pc = true) → e.eval s ≠ 0 →
      MExec c s τ pc s₁ τ₁ t₁ → MExec (.loop e c) s₁ τ₁ pc s₂ τ₂ t₂ →
      MExec (.loop e c) s τ pc s₂ τ₂ (t₁ ++ t₂)
  | loop_f {e c s τ pc} : (e.taint τ s = false ∨ pc = true) → e.eval s = 0 →
      MExec (.loop e c) s τ pc s τ []
  | loop_taint {e c s s' τ τ' t} : e.taint τ s = true →
      MExec (.loop e c) s (region (.loop e c) s τ) true s' τ' t →
      MExec (.loop e c) s τ false s' τ' t

def LowEq (τ : Tn) (s₁ s₂ : St) : Prop :=
  (∀ r, τ.reg r = false → s₁.reg r = s₂.reg r) ∧
  (∀ b o, τ.mem b o = false → s₁.mem b o = s₂.mem b o)

def Writes (c : Cmd) (s : St) (b : Nat) (o : Int) : Prop :=
  ∃ e, (b, e) ∈ c.stores ∧ ((∀ r ∈ e.fv, r ∉ c.defs) → e.eval s = o)

/-! ## Expressions -/

theorem eval_congr (e : Expr) (s t : St) (h : ∀ r ∈ e.fv, s.reg r = t.reg r) :
    e.eval s = e.eval t := by
  induction e with
  | const => rfl
  | reg r => exact h r (by simp [Expr.fv])
  | bin f a b iha ihb =>
    simp only [Expr.eval]; rw [iha, ihb] <;> intro r hr <;> exact h r (by simp [Expr.fv, hr])
  | sel c a b ihc iha ihb =>
    simp only [Expr.eval]; rw [ihc, iha, ihb] <;> intro r hr <;> exact h r (by simp [Expr.fv, hr])

theorem eval_low {τ : Tn} {s₁ s₂ : St} (hl : LowEq τ s₁ s₂) (e : Expr)
    (h : e.taint τ s₁ = false) : e.eval s₁ = e.eval s₂ := by
  induction e with
  | const => rfl
  | reg r => exact hl.1 r h
  | bin _ _ _ iha ihb => simp_all [Expr.taint, Expr.eval]
  | sel c _ _ ihc iha ihb =>
    simp only [Expr.taint, Bool.or_eq_false_iff] at h
    simp only [Expr.eval, ← ihc h.1]
    by_cases h0 : c.eval s₁ = 0 <;> simp [h0] at h ⊢
    · exact ihb h.2
    · exact iha h.2

/-! ## Confinement of the plain semantics -/

theorem exec_regs {c s s' t} (h : Exec size c s s' t) : ∀ r, r ∉ c.defs → s'.reg r = s.reg r := by
  induction h with
  | skip | store_in | store_out | check_ok | check_fail | loop_f => intros; rfl
  | assign | load_in | load_out => intro r hr; simp_all [Cmd.defs, St.setReg]
  | seq _ _ ih₁ ih₂ => intro r hr; simp only [Cmd.defs, List.mem_append, not_or] at hr; rw [ih₂ r hr.2, ih₁ r hr.1]
  | ite_t _ _ ih | ite_f _ _ ih =>
    intro r hr; simp only [Cmd.defs, List.mem_append, not_or] at hr; first | exact ih r hr.1 | exact ih r hr.2
  | loop_t _ _ _ ih₁ ih₂ => intro r hr; rw [ih₂ r hr, ih₁ r (by simpa [Cmd.defs] using hr)]

theorem exec_mem {c s s' t} (h : Exec size c s s' t) :
    ∀ b o, ¬ Writes c s b o → s'.mem b o = s.mem b o := by
  have sub_writes : ∀ {c₁ c₂ : Cmd} {s b o},
      (∀ x ∈ c₁.stores, x ∈ c₂.stores) → (∀ r ∈ c₁.defs, r ∈ c₂.defs) →
      ¬ Writes c₂ s b o → ¬ Writes c₁ s b o :=
    fun hs hd hw ⟨e, he, hx⟩ => hw ⟨e, hs _ he, fun h => hx fun r hr h' => h r hr (hd r h')⟩
  have step_writes : ∀ {c₁ c₂ c₃ : Cmd} {s s₁ : St} {t₁ b o},
      Exec size c₁ s s₁ t₁ → (∀ x ∈ c₂.stores, x ∈ c₃.stores) →
      (∀ r ∈ c₁.defs, r ∈ c₃.defs) → (∀ r ∈ c₂.defs, r ∈ c₃.defs) →
      ¬ Writes c₃ s b o → ¬ Writes c₂ s₁ b o := by
    intro c₁ c₂ c₃ s s₁ t₁ b o h₁ hs hd₁ hd₂ hw ⟨e, he, hx⟩
    exact hw ⟨e, hs _ he, fun hd => by
      rw [eval_congr e s s₁ fun r hr => (exec_regs size h₁ r fun h => hd r hr (hd₁ r h)).symm]
      exact hx fun r hr h => hd r hr (hd₂ r h)⟩
  induction h with
  | skip | load_in | load_out | store_out | check_ok | check_fail | loop_f | assign => intros; rfl
  | @store_in l b' e v s _ =>
    intro b o hw; simp only [St.setMem]; split
    · next hbo => obtain ⟨rfl, rfl⟩ := hbo; exact absurd ⟨e, by simp [Cmd.stores], fun _ => rfl⟩ hw
    · rfl
  | seq h₁ _ ih₁ ih₂ =>
    intro b o hw
    rw [ih₂ b o (step_writes h₁ (fun _ h => by simp [Cmd.stores, h]) (fun _ h => by simp [Cmd.defs, h]) (fun _ h => by simp [Cmd.defs, h]) hw),
        ih₁ b o (sub_writes (fun _ h => by simp [Cmd.stores, h]) (fun _ h => by simp [Cmd.defs, h]) hw)]
  | ite_t _ _ ih | ite_f _ _ ih =>
    intro b o hw; exact ih b o (sub_writes (fun _ h => by simp [Cmd.stores, h]) (fun _ h => by simp [Cmd.defs, h]) hw)
  | loop_t _ h₁ _ ih₁ ih₂ =>
    intro b o hw
    rw [ih₂ b o (step_writes h₁ (fun _ h => h) (fun _ h => by simp [Cmd.defs, h]) (fun _ h => h) hw),
        ih₁ b o (sub_writes (fun _ h => by simp [Cmd.stores, h]) (fun _ h => by simp [Cmd.defs, h]) hw)]

/-! ## The monitor runs the program -/

theorem mexec_exec {c s τ pc s' τ' t} (h : MExec size c s τ pc s' τ' t) :
    Exec size c s s' (t.map Prod.fst) := by
  induction h with
  | seq _ _ ih₁ ih₂ => rw [List.map_append]; exact .seq ih₁ ih₂
  | loop_t _ h0 _ _ ih₁ ih₂ => rw [List.map_append]; exact .loop_t h0 ih₁ ih₂
  | ite_taint _ _ ih | loop_taint _ _ ih => exact ih
  | ite_t _ h0 _ ih => exact .ite_t h0 ih
  | ite_f _ h0 _ ih => exact .ite_f h0 ih
  | _ => constructor <;> assumption

theorem mexec_high {c s τ pc s' τ' t} (h : MExec size c s τ pc s' τ' t) (hpc : pc = true) :
    (∀ r, τ.reg r = true → τ'.reg r = true) ∧ (∀ b o, τ.mem b o = true → τ'.mem b o = true) ∧
    ∀ x ∈ t, x.2 = false := by
  have comp : ∀ {τ₀ τ₁ τ₂ : Tn} {t₁ t₂ : List (Ev × Bool)},
      ((∀ r, τ₀.reg r = true → τ₁.reg r = true) ∧ (∀ b o, τ₀.mem b o = true → τ₁.mem b o = true) ∧ ∀ x ∈ t₁, x.2 = false) →
      ((∀ r, τ₁.reg r = true → τ₂.reg r = true) ∧ (∀ b o, τ₁.mem b o = true → τ₂.mem b o = true) ∧ ∀ x ∈ t₂, x.2 = false) →
      (∀ r, τ₀.reg r = true → τ₂.reg r = true) ∧ (∀ b o, τ₀.mem b o = true → τ₂.mem b o = true) ∧ ∀ x ∈ t₁ ++ t₂, x.2 = false :=
    fun h₁ h₂ => ⟨fun r h => h₂.1 r (h₁.1 r h), fun b o h => h₂.2.1 b o (h₁.2.1 b o h),
     fun x hx => (List.mem_append.1 hx).elim (h₁.2.2 x) (h₂.2.2 x)⟩
  induction h with
  | skip | check_ok | loop_f => simp
  | check_fail | store_out => subst hpc; simp
  | assign | load_in | load_out =>
    subst hpc; refine ⟨fun r h => by simp only [Tn.setReg]; split <;> simp_all, fun _ _ h => h, by simp⟩
  | store_in =>
    subst hpc; refine ⟨fun r h => by simpa [Tn.setMem] using h, fun b o h => by simp only [Tn.setMem, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false]; split <;> simp_all, by simp⟩
  | seq _ _ ih₁ ih₂ | loop_t _ _ _ _ ih₁ ih₂ => exact comp (ih₁ hpc) (ih₂ hpc)
  | ite_t _ _ _ ih | ite_f _ _ _ ih => exact ih hpc
  | ite_taint _ _ _ | loop_taint _ _ _ => cases hpc

/-! ## The region's taint covers both runs -/

theorem region_le {c s τ} : (∀ r, τ.reg r = true → (region c s τ).reg r = true) ∧
    (∀ b o, τ.mem b o = true → (region c s τ).mem b o = true) :=
  ⟨fun _ h => by simp [region, h], fun _ _ h => by simp [region, h]⟩

theorem region_defs {c s τ} : ∀ r ∈ c.defs, (region c s τ).reg r = true :=
  fun _ hr => by simp [region, hr]

theorem region_covers {c τ s₁ s₂} (hl : LowEq τ s₁ s₂) (b : Nat) (o : Int)
    (h : (region c s₁ τ).mem b o = false) : ¬ Writes c s₂ b o := by
  rintro ⟨e, he, hx⟩
  simp only [region, Bool.or_eq_false_iff, List.any_eq_false] at h
  have h2 := h.2 (b, e) he; simp [exact] at h2
  exact h2.2 ((eval_low hl e h2.1.2).trans (hx h2.1.1))

theorem low_mono {τ τ' : Tn} {s₁ s₂} (hl : LowEq τ s₁ s₂)
    (hr : ∀ r, τ.reg r = true → τ'.reg r = true)
    (hm : ∀ b o, τ.mem b o = true → τ'.mem b o = true) : LowEq τ' s₁ s₂ :=
  ⟨fun r h => hl.1 r (by cases h' : τ.reg r <;> simp_all),
   fun b o h => hl.2 b o (by cases h' : τ.mem b o <;> simp_all)⟩

theorem high {c s₁ s₂ s₁' s₂' τ τ' t₁ t₂} (h₁ : MExec size c s₁ τ true s₁' τ' t₁)
    (h₂ : Exec size c s₂ s₂' t₂) (hl : LowEq τ s₁ s₂)
    (hd : ∀ r ∈ c.defs, τ.reg r = true)
    (hw₁ : ∀ b o, τ.mem b o = false → ¬ Writes c s₁ b o)
    (hw₂ : ∀ b o, τ.mem b o = false → ¬ Writes c s₂ b o) : LowEq τ' s₁' s₂' := by
  obtain ⟨mr, mm, _⟩ := mexec_high size h₁ rfl
  have e₁ := mexec_exec size h₁
  refine ⟨fun r hr => ?_, fun b o hm => ?_⟩
  · have h0 : τ.reg r = false := by cases h' : τ.reg r <;> simp_all
    have hn : r ∉ c.defs := fun hc => by simp [hd r hc] at h0
    rw [exec_regs size e₁ r hn, exec_regs size h₂ r hn]; exact hl.1 r h0
  · have h0 : τ.mem b o = false := by cases h' : τ.mem b o <;> simp_all
    rw [exec_mem size e₁ b o (hw₁ b o h0), exec_mem size h₂ b o (hw₂ b o h0)]; exact hl.2 b o h0

/-! ## Noninterference -/

theorem lowEq_refl (τ : Tn) (s : St) : LowEq τ s s := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem tainted_region {c s₁ s₂ s₁' s₂' τ τ' t₁ t₂}
    (h₁ : MExec size c s₁ (region c s₁ τ) true s₁' τ' t₁) (h₂ : Exec size c s₂ s₂' t₂)
    (hl : LowEq τ s₁ s₂) : LowEq τ' s₁' s₂' ∧ ∀ ev, (ev, true) ∈ t₁ → ev ∈ t₂ :=
  ⟨high size h₁ h₂ (low_mono hl region_le.1 region_le.2) region_defs
    (fun b o h => region_covers (lowEq_refl τ s₁) b o h) (fun b o h => region_covers hl b o h),
   fun _ hev => by have := (mexec_high size h₁ rfl).2.2 _ hev; simp at this⟩

theorem setReg_low {τ : Tn} {s₁ s₂ : St} (hl : LowEq τ s₁ s₂) (r : Nat) (x : Bool) (v₁ v₂ : Int)
    (hv : x = false → v₁ = v₂) : LowEq (τ.setReg r x) (s₁.setReg r v₁) (s₂.setReg r v₂) :=
  ⟨fun y hy => by simp only [Tn.setReg, St.setReg] at hy ⊢; split <;> first | exact hv (by simp_all) | exact hl.1 y (by simp_all),
   hl.2⟩

private theorem ni_seq {τ₁ τ₂ : Tn} {s₁ s₂ s₁' s₂' : St} {t₁ t₁' : List (Ev × Bool)} {t₂ t₂' : List Ev}
    (h₁ : LowEq τ₁ s₁ s₂ ∧ ∀ ev, (ev, true) ∈ t₁ → ev ∈ t₂)
    (h₂ : LowEq τ₁ s₁ s₂ → LowEq τ₂ s₁' s₂' ∧ ∀ ev, (ev, true) ∈ t₁' → ev ∈ t₂') :
    LowEq τ₂ s₁' s₂' ∧ ∀ ev, (ev, true) ∈ t₁ ++ t₁' → ev ∈ t₂ ++ t₂' :=
  let ⟨l₂, f₂⟩ := h₂ h₁.1
  ⟨l₂, fun ev hev => (List.mem_append.1 hev).elim
    (fun h => List.mem_append_left _ (h₁.2 ev h)) (fun h => List.mem_append_right _ (f₂ ev h))⟩

/-- **Termination-insensitive noninterference.** -/
theorem ni {c s₁ τ pc s₁' τ' t₁} (h₁ : MExec size c s₁ τ pc s₁' τ' t₁) (hpc : pc = false) :
    ∀ {s₂ s₂' t₂}, Exec size c s₂ s₂' t₂ → LowEq τ s₁ s₂ →
      LowEq τ' s₁' s₂' ∧ ∀ ev, (ev, true) ∈ t₁ → ev ∈ t₂ := by
  have store_hi : ∀ {l b e v s₁ s₂ s₂' t₂ τ}, Exec size (.store l b e v) s₂ s₂' t₂ →
      LowEq τ s₁ s₂ → ∀ (s₁' : St) (τ' : Tn),
      s₁'.reg = s₁.reg → τ'.reg = τ.reg →
      (∀ b' o, τ'.mem b' o = false → b' ≠ b ∧ τ.mem b' o = false ∧ s₁'.mem b' o = s₁.mem b' o) →
      LowEq τ' s₁' s₂' := fun h₂ hl s₁' τ' hsr htr hmem =>
    ⟨fun r h => by rw [hsr, exec_regs size h₂ r (by simp [Cmd.defs])]; exact hl.1 r (htr ▸ h),
     fun b' o h => by
      obtain ⟨hb, ht, hs⟩ := hmem b' o h
      rw [hs, exec_mem size h₂ b' o fun ⟨x, hx, _⟩ => hb (by simp [Cmd.stores] at hx; exact hx.1)]
      exact hl.2 b' o ht⟩
  induction h₁ with
  | skip => intro _ _ _ h₂ hl; cases h₂; exact ⟨hl, by simp⟩
  | @assign r e s τ pc =>
    intro _ _ _ h₂ hl; subst hpc; cases h₂
    exact ⟨setReg_low hl r _ _ _ fun h => eval_low hl e (by simpa using h), by simp⟩
  | @load_in l r b e s τ pc hi =>
    intro _ _ _ h₂ hl; subst hpc; cases h₂ with
    | load_in _ =>
      refine ⟨setReg_low hl r _ _ _ fun h => ?_, by simp⟩
      simp only [Bool.or_false, Bool.or_eq_false_iff] at h
      rw [← eval_low hl e h.1]; exact hl.2 b _ h.2
    | load_out hi₂ =>
      refine ⟨setReg_low hl r _ _ _ fun h => ?_, by simp⟩
      simp only [Bool.or_false, Bool.or_eq_false_iff] at h
      exact absurd (eval_low hl e h.1 ▸ hi) hi₂
  | @load_out l r b e s τ pc hi =>
    intro _ _ _ h₂ hl; subst hpc; cases h₂ with
    | load_in hi₂ =>
      refine ⟨setReg_low hl r _ _ _ fun h => absurd (eval_low hl e (by simpa using h) ▸ hi₂) hi,
        fun ev hev => ?_⟩
      simp only [List.mem_singleton, Prod.mk.injEq, Bool.or_false] at hev
      exact absurd (eval_low hl e (by simpa using hev.2) ▸ hi₂) hi
    | load_out _ =>
      refine ⟨setReg_low hl r _ _ _ fun _ => rfl, fun ev hev => ?_⟩
      simp only [List.mem_singleton, Prod.mk.injEq, Bool.or_false] at hev
      rw [hev.1, eval_low hl e (by simpa using hev.2)]; simp
  | @store_in l b e v s τ pc hi =>
    intro _ _ _ h₂ hl; subst hpc
    cases he : e.taint τ s with
    | false =>
      have hoff := eval_low hl e he
      cases h₂ with
      | store_out hi₂ => exact absurd (hoff ▸ hi) hi₂
      | store_in _ =>
        refine ⟨⟨hl.1, fun b' o h => ?_⟩, by simp⟩
        simp only [Bool.false_and, Bool.false_eq_true, ite_false, Tn.setMem, St.setMem,
          Bool.or_false, ← hoff] at h ⊢
        split
        · exact eval_low hl v (by simp_all)
        · next hbo => simp only [hbo, ite_false] at h; exact hl.2 b' o h
    | true =>
      refine ⟨store_hi h₂ hl _ _ rfl rfl fun b' o h => ?_, by simp⟩
      have hb : b' ≠ b := fun hb => by subst hb; simp [Tn.setMem, Tn.taintAlloc] at h
      exact ⟨hb, by simpa [Tn.setMem, Tn.taintAlloc, he, hb] using h, by simp [St.setMem, hb]⟩
  | @store_out l b e v s τ pc hi =>
    intro _ _ _ h₂ hl; subst hpc
    cases he : e.taint τ s with
    | false =>
      have hoff := eval_low hl e he
      cases h₂ with
      | store_in hi₂ => exact absurd (hoff ▸ hi₂) hi
      | store_out _ =>
        refine ⟨by simpa [he] using hl, fun ev hev => ?_⟩
        simp only [List.mem_singleton, Prod.mk.injEq] at hev; rw [hev.1, hoff]; simp
    | true =>
      refine ⟨store_hi h₂ hl _ _ rfl (by simp [Tn.taintAlloc]) fun b' o h => ?_, by simp⟩
      have hb : b' ≠ b := fun hb => by subst hb; simp [Tn.taintAlloc] at h
      exact ⟨hb, by simpa [Tn.taintAlloc, he, hb] using h, rfl⟩
  | check_ok => intro _ _ _ h₂ hl; cases h₂ <;> exact ⟨hl, by simp⟩
  | @check_fail l e s τ pc h0 =>
    intro _ _ _ h₂ hl; subst hpc
    refine ⟨by cases h₂ <;> exact hl, fun ev hev => ?_⟩
    simp only [List.mem_singleton, Prod.mk.injEq, Bool.or_false] at hev
    have := eval_low hl e (by simpa using hev.2)
    cases h₂ with
    | check_ok h₀ => exact absurd (this ▸ h₀) h0
    | check_fail => rw [hev.1, this]; simp
  | seq _ _ ih₁ ih₂ =>
    intro _ _ _ h₂ hl; cases h₂ with | seq e₁ e₂ => exact ni_seq (ih₁ hpc e₁ hl) (ih₂ hpc e₂)
  | @ite_t e _ _ s _ τ _ _ _ ht h0 _ ih =>
    intro _ _ _ h₂ hl; subst hpc; have he : e.taint τ s = false := by simpa using ht
    cases h₂ with
    | ite_t _ e₂ => exact ih rfl e₂ hl
    | ite_f h₀ _ => exact absurd (eval_low hl e he ▸ h₀) h0
  | @ite_f e _ _ s _ τ _ _ _ ht h0 _ ih =>
    intro _ _ _ h₂ hl; subst hpc; have he : e.taint τ s = false := by simpa using ht
    cases h₂ with
    | ite_t h₀ _ => exact absurd (eval_low hl e he ▸ h0) h₀
    | ite_f _ e₂ => exact ih rfl e₂ hl
  | ite_taint _ h₁ _ | loop_taint _ h₁ _ => intro _ _ _ h₂ hl; exact tainted_region size h₁ h₂ hl
  | @loop_t e _ s _ _ τ _ _ _ _ _ ht h0 _ _ ih₁ ih₂ =>
    intro _ _ _ h₂ hl; subst hpc; have he : e.taint τ s = false := by simpa using ht
    cases h₂ with
    | loop_t _ e₁ e₂ => exact ni_seq (ih₁ rfl e₁ hl) (ih₂ rfl e₂)
    | loop_f h₀ => exact absurd (eval_low hl e he ▸ h0) (by simpa using h₀)
  | @loop_f e _ s τ _ ht h0 =>
    intro _ _ _ h₂ hl; subst hpc; have he : e.taint τ s = false := by simpa using ht
    cases h₂ with
    | loop_t h₀ _ _ => exact absurd (eval_low hl e he ▸ h0) h₀
    | loop_f => exact ⟨hl, by simp⟩

def launchTaint (gen : Nat → Int → Bool) : Tn := ⟨fun _ => false, gen⟩

/-- **A DEFINITE fault does not depend on generated bytes.** -/
theorem definite_fault_real {c : Cmd} {gen : Nat → Int → Bool} {s₁ s₂ s₁' s₂' : St}
    {τ' : Tn} {t₁ : List (Ev × Bool)} {t₂ : List Ev}
    (h₁ : MExec size c s₁ (launchTaint gen) false s₁' τ' t₁) (h₂ : Exec size c s₂ s₂' t₂)
    (hr : ∀ r, s₁.reg r = s₂.reg r) (hm : ∀ b o, gen b o = false → s₁.mem b o = s₂.mem b o)
    {ev : Ev} (hev : (ev, true) ∈ t₁) : ev ∈ t₂ :=
  (ni size h₁ rfl h₂ ⟨fun r _ => hr r, hm⟩).2 ev hev

/-! ## Termination is needed -/

def c₀ : Cmd := .seq (.load 0 0 0 (.const 0)) (.seq (.loop (.reg 0) .skip) (.check 1 (.const 1)))
def sz₀ : Nat → Int := fun _ => 1
def st₀ (v : Int) : St := ⟨fun _ => 0, fun _ _ => v⟩

theorem loop_spin {c s s' t} (h : Exec sz₀ c s s' t) : c = .loop (.reg 0) .skip → s.reg 0 = 0 := by
  induction h with
  | loop_t h0 hb _ _ ih₂ => intro hc; cases hc; cases hb; exact absurd (ih₂ rfl) h0
  | loop_f h0 => intro hc; cases hc; exact h0
  | _ => intro hc; cases hc

theorem needs_termination :
    (∃ s' τ' t, MExec sz₀ c₀ (st₀ 0) (launchTaint fun _ _ => true) false s' τ' t ∧
      ((1, 1), true) ∈ t) ∧
    LowEq (launchTaint fun _ _ => true) (st₀ 0) (st₀ 1) ∧
    ¬ ∃ s' t, Exec sz₀ c₀ (st₀ 1) s' t := by
  refine ⟨⟨_, _, _, .seq (.load_in (by simp [Inb, sz₀, Expr.eval]))
    (.seq (.loop_taint rfl (.loop_f (.inr rfl) rfl)) (.check_fail (by decide))),
    by simp [Expr.taint, Expr.eval]⟩, ⟨fun _ _ => rfl, fun _ _ h => by simp [launchTaint] at h⟩, ?_⟩
  rintro ⟨_, _, h⟩
  cases h with | seq h₁ h₂ => cases h₂ with | seq h₃ _ => cases h₁ with
    | load_in => exact absurd (loop_spin h₃ rfl) (by simp [St.setReg, st₀, Expr.eval])
    | load_out hi => exact hi (by simp [Inb, sz₀, Expr.eval])

end AIRLean.TaintNI
