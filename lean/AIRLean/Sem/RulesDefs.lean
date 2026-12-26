import AIRLean.Sem.Shadow

/-!
# Verdict rules of the taint monitor

Decides `Tier` (`.definite` or `.suspect`) from a fault and its shadows (`AIRLean.Sem.Shadow`),
with `*_definite` lemmas proving DEFINITE requires an untainted path and exact decisive shadow.
-/

namespace AIRLean.Sem.Rules
open AIRLean.Sem.Shadow

inductive Tier where
  | definite | suspect
  deriving Repr, DecidableEq, Inhabited

theorem Lvl.join_eq_exact {a b : Lvl} : a.join b = .exact ↔ a = .exact ∧ b = .exact := by
  cases a <;> cases b <;> simp [Lvl.join]

theorem Sh.join_isExact {a b : Sh} (h : (a.join b).isExact = true) :
    a.isExact = true ∧ b.isExact = true := by
  unfold Sh.join at h
  split at h
  · next h' => simp only [Bool.and_eq_true, beq_iff_eq] at h'; simp_all [Sh.isExact]
  · split at h
    · next h' => simp only [Bool.and_eq_true, beq_iff_eq] at h'; simp_all [Sh.isExact]
    · simp only [Sh.isExact, beq_iff_eq] at h ⊢
      have key : ∀ c : Bool, (if c = true then Lvl.gen else a.lvl.join b.lvl) = .exact →
          a.lvl = .exact ∧ b.lvl = .exact := by
        intro c hc; cases c
        · exact Lvl.join_eq_exact.1 (by simpa using hc)
        · simp at hc
      exact key _ h

theorem Sh.approx_not_exact (s : Sh) : s.approx.isExact = false := by
  simp only [Sh.approx, Sh.isExact]; cases s.lvl <;> rfl

theorem freeze_exact {x : Sh} (h : (match x.bad with
      | some b => if b.kind.keptByFreeze then x else { lvl := .both }
      | none => x : Sh).isExact = true) :
    x.isExact = true ∧ (x.bad.isNone ∨ ∃ b, x.bad = some b ∧ b.kind.keptByFreeze = true) := by
  split at h
  · next b hb =>
    split at h
    · next hk => exact ⟨h, .inr ⟨b, hb, hk⟩⟩
    · cases h
  · next hb => exact ⟨h, .inl (by simp [hb])⟩

theorem mulSh_exact {x y : Sh} {xz yz : Bool} (h : (mulSh x y xz yz).isExact = true) :
    x.isExact = true ∧ y.isExact = true := by
  have key : ∀ (c₁ c₂ : Bool) (A B : Option Bad),
      (if c₁ then ({ lvl := .gen, bad := A } : Sh) else if c₂ then { lvl := .gen, bad := B }
        else x.join y).isExact = true → (x.join y).isExact = true := by
    intro c₁ c₂ _ _; cases c₁ <;> cases c₂ <;> simp [Sh.isExact]
  exact Sh.join_isExact (key _ _ _ _ h)

/-! ## Tiers -/

def tierOf (p : Path) (s : Sh) : Tier := if !p.high && s.isExact then .definite else .suspect

theorem tierOf_definite {p : Path} {s : Sh} :
    tierOf p s = .definite ↔ p.high = false ∧ s.isExact = true := by
  unfold tierOf; cases p.high <;> cases s.isExact <;> simp

def oobTier (p : Path) (addr : Sh) (roundtrip : Bool) : Tier :=
  if roundtrip then .suspect else tierOf p addr

theorem oobTier_definite {p : Path} {a : Sh} {rt : Bool} (h : oobTier p a rt = .definite) :
    rt = false ∧ p.high = false ∧ a.isExact = true := by
  unfold oobTier at h; cases rt
  · exact ⟨rfl, tierOf_definite.1 h⟩
  · cases h

def divTier (p : Path) (divisor : Sh) : Tier := tierOf p divisor

theorem divTier_definite {p : Path} {d : Sh} (h : divTier p d = .definite) :
    p.high = false ∧ d.isExact = true := tierOf_definite.1 h

def divOverflowTier (p : Path) (a d : Sh) : Tier :=
  if !p.high && a.bitsExact && d.bitsExact then .definite else .suspect

theorem divOverflowTier_definite {p : Path} {a d : Sh} (h : divOverflowTier p a d = .definite) :
    p.high = false ∧ a.bitsExact = true ∧ d.bitsExact = true := by
  unfold divOverflowTier at h; split at h
  · next hc => simpa [and_assoc] using hc
  · cases h

def unreachableTier (p : Path) : Tier := if p.high then .suspect else .definite

theorem unreachableTier_definite {p : Path} (h : unreachableTier p = .definite) :
    p.high = false := by
  unfold unreachableTier at h; cases hp : p.high <;> simp_all

inductive Use where
  | address | divisor | branch (devStores : Bool) | store
  deriving Repr, DecidableEq

def badUseTier (p : Path) (s : Sh) (u : Use) : Option Tier :=
  match s.bad with
  | none => none
  | some b =>
    if b.kind.garbage && u == .branch false then none
    else if b.kind == .gepOob then some .suspect
    else if b.kind == .overflow && u == .store then some .suspect
    else some (if !p.high && !b.taint then .definite else .suspect)

theorem badUseTier_definite {p : Path} {s : Sh} {u : Use} (h : badUseTier p s u = some .definite) :
    p.high = false ∧ ∃ b, s.bad = some b ∧ b.taint = false ∧ b.kind ≠ .gepOob ∧
      ¬(b.kind = .overflow ∧ u = .store) ∧ ¬(b.kind.garbage = true ∧ u = .branch false) := by
  unfold badUseTier at h; split at h
  · cases h
  · next b hb =>
    by_cases g : (b.kind.garbage && u == .branch false) = true
    · simp [g] at h
    · simp only [g, Bool.false_eq_true, ite_false] at h
      by_cases k : (b.kind == .gepOob) = true
      · simp [k] at h
      · simp only [k, Bool.false_eq_true, ite_false] at h
        by_cases o : (b.kind == .overflow && u == .store) = true
        · simp [o] at h
        · simp only [o, Bool.false_eq_true, ite_false, Option.some.injEq] at h
          have h' : p.high = false ∧ b.taint = false := by
            cases h1 : p.high <;> cases h2 : b.taint <;> simp_all
          exact ⟨h'.1, b, hb, h'.2, by simpa using k, by simpa using o, by simpa using g⟩

theorem badUseTier_raise (p : Path) (s : Sh) (u : Use) : badUseTier p s.raise u ≠ some .definite := by
  intro h; obtain ⟨_, b, hb, ht, _⟩ := badUseTier_definite h
  simp only [Sh.raise, Option.map_eq_some_iff] at hb; obtain ⟨_, _, rfl⟩ := hb; cases ht

theorem badUseTier_garbage_branch {p : Path} {s : Sh} {b : Bad} (hb : s.bad = some b)
    (hg : b.kind.garbage = true) : badUseTier p s (.branch false) = none := by
  simp [badUseTier, hb, hg]

theorem branch_enters {p : Path} {fi : FnInfo} {d bb : Nat} {c : Sh}
    (h : (p.branch fi d bb c).2 = true) : p.high = false ∧ (c.isExact && c.bad.isNone) = false := by
  unfold Path.branch at h; split at h
  · cases h
  · exact ⟨by simp_all, by cases he : c.isExact; rfl; cases hb : c.bad <;> simp_all⟩

end AIRLean.Sem.Rules
