import AIRLean.Sem.RulesDefs
import AIRLean.Taint.TaintNIFull

namespace AIRLean.Sem.Rules
open AIRLean.Sem.Shadow

section Join
open AIRLean.TaintNIFull
variable {V B K F : Type}

def lvlAll (l : List Lvl) : Lvl := l.foldr Lvl.join .exact

theorem lvlAll_exact {l : List Lvl} : lvlAll l = .exact ↔ ∀ x ∈ l, x = .exact := by
  induction l with
  | nil => simp [lvlAll]
  | cons _ _ ih =>
    simp only [lvlAll, List.foldr_cons, Lvl.join_eq_exact, List.mem_cons, forall_eq_or_imp] at ih ⊢
    rw [ih]

def lagree {X : Type} (l : Lvl) (v w : X) : Prop := l = .exact → v = w

theorem agrees_exact {X : Type} {ls : List Lvl} {vs ws : List X}
    (h : Agrees lagree ls vs ws) (he : ∀ x ∈ ls, x = .exact) : vs = ws := by
  induction ls generalizing vs ws with
  | nil => cases vs <;> cases ws <;> simp_all [Agrees]
  | cons _ _ ih =>
    cases vs <;> cases ws <;> simp only [Agrees] at h
    simp only [List.mem_cons, forall_eq_or_imp] at he
    rw [h.1 he.1, ih h.2 he.2]

theorem agrees_replicate_l {X : Type} (l : Lvl) :
    ∀ (n : Nat) (xs ys : List X), xs.length = n → ys.length = n → (l = .exact → xs = ys) →
      Agrees lagree (List.replicate n l) xs ys
  | 0, [], [], _, _, _ => trivial
  | n + 1, _ :: _, _ :: _, hx, hy, h =>
    ⟨fun e => by simpa using congrArg List.head? (h e),
     agrees_replicate_l l n _ _ (by simpa using hx) (by simpa using hy)
       (fun e => by simpa using congrArg List.tail (h e))⟩

def det : Except F (Option V) → Bool | .ok none => false | _ => true

def joinMon (S : Sem V B K F) (cls : K → Lvl) : Mon V B K Lvl Lvl where
  top := .both; btop := .both; exact := (· == .exact)
  rsh k shs vs := if det (S.sem k vs) then lvlAll shs else (lvlAll shs).join (cls k)
  fex _ shs _ := lvlAll shs == .exact
  dsh _ bs := lvlAll bs
  esh n l := List.replicate n l

def joinView (S : Sem V B K F) (hS : SemOK S) (cls : K → Lvl) (hcls : ∀ k, cls k ≠ .exact) :
    View S (joinMon S cls) where
  agree := lagree; bagree := lagree
  agree_top := fun _ _ h => by cases h
  bagree_top := fun _ _ h => by cases h
  exact_eq := fun _ _ _ he h => h (by simpa [joinMon] using he)
  res_sound := by
    intro k _ _ _ _ _ _ _ hA h₁ h₂ hv hw he
    simp only [joinMon] at he; split at he
    · next hd =>
      have hvw := agrees_exact hA (lvlAll_exact.1 he); subst hvw
      rw [h₁] at h₂ hd; cases h₂
      rcases hv with rfl | rfl
      · rcases hw with h | h <;> cases h; rfl
      · simp [det] at hd
    · exact absurd (Lvl.join_eq_exact.1 he).2 (hcls k)
  fault_sound := fun _ _ _ _ _ he hA h => by
    simp only [joinMon, beq_iff_eq] at he; rwa [← agrees_exact hA (lvlAll_exact.1 he)]
  dsh_sound := fun _ _ _ _ hA he => agrees_exact hA (lvlAll_exact.1 he) |> fun e => by rw [e]
  esh_sound := fun n sh v w h =>
    agrees_replicate_l sh n _ _ (hS.enc_len n v) (hS.enc_len n w) fun e => by rw [h e]

theorem ni_join (S : Sem V B K F) (hS : SemOK S) (cls : K → Lvl) (hcls : ∀ k, cls k ≠ .exact)
    {P : Prog K} {T : Tabs} (hR : RootsOK S P T) (hC : RegionsOK P T)
    {orc₁ orc₂ : Nat → Nat → List V → V} {m : MCf V B Lvl Lvl} {b i : Nat} {f : Flt F V}
    (h₁ : MReach S (joinMon S cls) P T orc₁ m (b, i, f)) (hpc : m.pc = none) {s₂ : St V B}
    (hr : ∀ r, m.τ.reg r = .exact → m.c.s.reg r = s₂.reg r)
    (hm : ∀ α o, m.τ.mem α o = .exact → m.c.s.mem α o = s₂.mem α o)
    (hroot : RootInv S P T s₂) {r₂ : Res V B F} (h₂ : Reach S P orc₂ ⟨m.c.b, m.c.i, s₂⟩ r₂) :
    SameOrEarlierFault S (joinMon S cls) P T orc₁ m b i f r₂ :=
  ni (joinView S hS cls hcls) hS hR hC h₁ hpc ⟨hr, hm⟩ hroot h₂

end Join

section Example
open AIRLean.TaintNIFull

private def divSem : Sem Int Int Unit String where
  sem _ vs := match vs with
    | [a, b] => if b = 0 then .error "div0" else .ok (some (a / b))
    | _ => .error "arity"
  tsel _ v := .ok v.toNat; addr _ := none; size _ := 0
  enc n v := List.replicate n v; dec _ _ := 0; stF _ _ := none; prov _ := none

example : MReach divSem (joinMon divSem fun _ => .apx) [⟨[], [.op 0 () [1, 2]], .ret⟩]
    ⟨fun _ => (fun _ => false, none), fun _ => none⟩ (fun _ _ _ => 0)
    ⟨⟨0, 0, ⟨fun r => if r = 1 then 7 else 0, fun _ _ => 0⟩⟩, ⟨fun _ => .exact, fun _ _ => .exact⟩,
      none⟩ (0, 0, .prim "div0") :=
  .here (by simp [mstep, divSem, joinMon, lvlAll, Lvl.join])

end Example
end AIRLean.Sem.Rules
