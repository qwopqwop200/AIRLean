import AIRLean.Prove.IdealRealDefs

/-!
# Opt-in `ideal_real` algebraic equivalence tier (strictly separated from bit-exact IEEE-754)

Provides a **strictly opt-in** algebraic equivalence checker over the rationals (`Rat`, valid over
`Q` and any field extension such as `R`) for checking algebraic reassociation, commutativity,
distributivity, FMA decomposition, and split-K / tiled GEMM reduction equivalence.

**CRITICAL SEPARATION**: `EquivTier.idealReal` is **never** conflated with IEEE-754 bit-exact
equivalence (`Prove/Equiv.lean` / `EquivTier.bitExact`). Floating-point rounding, FMA single
rounding, NaN payloads, signed zeros, subnormal flush-to-zero, and overflow are intentionally
ignored in `ideal_real` mode and explicitly labeled as such (`EquivTier.label`).

## Canonical normalizer
`RealPoly` represents a multivariate rational polynomial as a strictly sorted list of
`(monomial, coeff)` pairs (`List (List Nat × Rat)`), where:
* each monomial `List Nat` is sorted in non-decreasing variable-ID order,
* terms are strictly ordered by lexicographic monomial comparison `monoCmp`,
* equal monomials are coalesced by summing coefficients, and
* zero coefficients are dropped.

`idealRealEquivB e1 e2` decides algebraic equivalence by comparing canonical normal forms:
`RealPoly.ofExpr e1 == RealPoly.ofExpr e2`.

## Main results
* `RealPoly.eval_ofExpr` — `∀ e ρ, (RealPoly.ofExpr e).eval ρ = e.eval ρ`.
* `idealRealEquivB_sound` — `idealRealEquivB e1 e2 = true → ∀ ρ : Nat → Rat, e1.eval ρ = e2.eval ρ`.
* `idealReal_never_bitExact` — `EquivTier.idealReal ≠ EquivTier.bitExact` (type-level separation).
-/


namespace AIRLean.Prove

/-- Explicit type-level separation: opt-in `idealReal` is never equal to `bitExact`. -/
theorem idealReal_never_bitExact : EquivTier.idealReal ≠ EquivTier.bitExact := by
  intro h
  cases h


/-- The human-readable labels of `idealReal` and `bitExact` are distinct. -/
theorem EquivTier.label_ne : EquivTier.idealReal.label ≠ EquivTier.bitExact.label := by
  decide


/-! ## Canonical multivariate rational polynomial normalizer (`RealPoly`) -/


/-! ## Soundness proofs -/


private theorem monoCmp_eq_iff : ∀ (m1 m2 : List Nat), monoCmp m1 m2 = .eq → m1 = m2
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [monoCmp] at h
  | _ :: _, [], h => by simp [monoCmp] at h
  | x :: xs, y :: ys, h => by
    unfold monoCmp at h
    cases hc : compare x y with
    | lt => simp [hc] at h
    | gt => simp [hc] at h
    | eq =>
      simp only [hc] at h
      have hxy : x = y := by
        simp only [Ord.compare, compareOfLessAndEq] at hc
        split at hc
        · cases hc
        · split at hc
          · assumption
          · cases hc
      rw [hxy, monoCmp_eq_iff xs ys h]


private theorem evalMono_mulMono (ρ : Nat → Rat) :
    ∀ (xs ys : List Nat), evalMono ρ (mulMono xs ys) = evalMono ρ xs * evalMono ρ ys
  | [], ys => by simp [mulMono, evalMono]
  | x :: xs, [] => by simp [mulMono, evalMono]
  | x :: xs, y :: ys => by
    unfold mulMono
    split
    · simp only [evalMono]
      rw [evalMono_mulMono ρ xs (y :: ys)]
      simp only [evalMono]
      grind
    · simp only [evalMono]
      rw [evalMono_mulMono ρ (x :: xs) ys]
      simp only [evalMono]
      grind


private theorem evalPolyTerms_addPolyTerms (ρ : Nat → Rat) :
    ∀ (xs ys : List (List Nat × Rat)),
      evalPolyTerms ρ (addPolyTerms xs ys) = evalPolyTerms ρ xs + evalPolyTerms ρ ys
  | [], ys => by simp [addPolyTerms, evalPolyTerms]; grind
  | (m1, c1) :: xs, [] => by simp [addPolyTerms, evalPolyTerms]; grind
  | (m1, c1) :: xs, (m2, c2) :: ys => by
    unfold addPolyTerms
    cases hcmp : monoCmp m1 m2 with
    | lt =>
      simp only [evalPolyTerms]
      rw [evalPolyTerms_addPolyTerms ρ xs ((m2, c2) :: ys)]
      simp only [evalPolyTerms]
      grind
    | gt =>
      simp only [evalPolyTerms]
      rw [evalPolyTerms_addPolyTerms ρ ((m1, c1) :: xs) ys]
      simp only [evalPolyTerms]
      grind
    | eq =>
      have hm : m1 = m2 := monoCmp_eq_iff m1 m2 hcmp
      subst hm
      dsimp only
      split
      · rename_i hzero
        have hz : c1 + c2 = 0 := beq_iff_eq.mp hzero
        rw [evalPolyTerms_addPolyTerms ρ xs ys]
        simp only [evalPolyTerms]
        grind
      · simp only [evalPolyTerms]
        rw [evalPolyTerms_addPolyTerms ρ xs ys]
        grind


private theorem evalPolyTerms_negPolyTerms (ρ : Nat → Rat) :
    ∀ (xs : List (List Nat × Rat)),
      evalPolyTerms ρ (negPolyTerms xs) = -(evalPolyTerms ρ xs)
  | [] => by simp [negPolyTerms, evalPolyTerms]
  | (m, c) :: xs => by
    simp only [negPolyTerms, List.map_cons, evalPolyTerms]
    rw [← negPolyTerms, evalPolyTerms_negPolyTerms ρ xs]
    grind


private theorem evalPolyTerms_scale_fold (ρ : Nat → Rat) (m : List Nat) (c : Rat) :
    ∀ (ys acc : List (List Nat × Rat)),
      evalPolyTerms ρ
        (ys.foldl (fun acc (p : List Nat × Rat) =>
          let c' := c * p.2
          if c' == 0 then acc else addPolyTerms acc [(mulMono m p.1, c')]) acc) =
      evalPolyTerms ρ acc + (c * evalMono ρ m) * evalPolyTerms ρ ys
  | [], acc => by simp [evalPolyTerms]; grind
  | (m2, c2) :: ys, acc => by
    simp only [List.foldl_cons]
    rw [evalPolyTerms_scale_fold ρ m c ys]
    split
    · rename_i hzero
      have hz : c * c2 = 0 := beq_iff_eq.mp hzero
      simp only [evalPolyTerms]
      grind
    · rw [evalPolyTerms_addPolyTerms]
      simp only [evalPolyTerms, evalMono_mulMono]
      grind


private theorem evalPolyTerms_scalePolyTerms (ρ : Nat → Rat) (m : List Nat) (c : Rat)
    (ys : List (List Nat × Rat)) :
    evalPolyTerms ρ (scalePolyTerms m c ys) = (c * evalMono ρ m) * evalPolyTerms ρ ys := by
  unfold scalePolyTerms
  split
  · rename_i hzero
    have hz : c = 0 := beq_iff_eq.mp hzero
    simp [evalPolyTerms, hz]
  · rw [evalPolyTerms_scale_fold]
    simp [evalPolyTerms]
    grind


private theorem evalPolyTerms_mul_fold (ρ : Nat → Rat) (ys : List (List Nat × Rat)) :
    ∀ (xs acc : List (List Nat × Rat)),
      evalPolyTerms ρ
        (xs.foldl (fun acc (p : List Nat × Rat) =>
          addPolyTerms acc (scalePolyTerms p.1 p.2 ys)) acc) =
      evalPolyTerms ρ acc + evalPolyTerms ρ xs * evalPolyTerms ρ ys
  | [], acc => by simp [evalPolyTerms]; grind
  | (m, c) :: xs, acc => by
    simp only [List.foldl_cons]
    rw [evalPolyTerms_mul_fold ρ ys xs, evalPolyTerms_addPolyTerms, evalPolyTerms_scalePolyTerms]
    simp only [evalPolyTerms]
    grind


private theorem evalPolyTerms_mulPolyTerms (ρ : Nat → Rat) (xs ys : List (List Nat × Rat)) :
    evalPolyTerms ρ (mulPolyTerms xs ys) = evalPolyTerms ρ xs * evalPolyTerms ρ ys := by
  unfold mulPolyTerms
  rw [evalPolyTerms_mul_fold]
  simp [evalPolyTerms]
  grind


/-- `RealPoly.add` preserves rational evaluation. -/
theorem RealPoly.eval_add (ρ : Nat → Rat) (p q : RealPoly) :
    (p.add q).eval ρ = p.eval ρ + q.eval ρ :=
  evalPolyTerms_addPolyTerms ρ p.terms q.terms


/-- `RealPoly.neg` preserves rational evaluation. -/
theorem RealPoly.eval_neg (ρ : Nat → Rat) (p : RealPoly) :
    p.neg.eval ρ = -(p.eval ρ) :=
  evalPolyTerms_negPolyTerms ρ p.terms


/-- `RealPoly.sub` preserves rational evaluation. -/
theorem RealPoly.eval_sub (ρ : Nat → Rat) (p q : RealPoly) :
    (p.sub q).eval ρ = p.eval ρ - q.eval ρ := by
  simp only [RealPoly.sub, RealPoly.eval_add, RealPoly.eval_neg]
  grind


/-- `RealPoly.mul` preserves rational evaluation. -/
theorem RealPoly.eval_mul (ρ : Nat → Rat) (p q : RealPoly) :
    (p.mul q).eval ρ = p.eval ρ * q.eval ρ :=
  evalPolyTerms_mulPolyTerms ρ p.terms q.terms


/-- `RealPoly.const` preserves rational evaluation. -/
theorem RealPoly.eval_const (ρ : Nat → Rat) (q : Rat) :
    (RealPoly.const q).eval ρ = q := by
  unfold RealPoly.const RealPoly.eval
  split
  · rename_i hzero
    have hz : q = 0 := beq_iff_eq.mp hzero
    simp [evalPolyTerms, hz]
  · simp [evalPolyTerms, evalMono]
    grind


/-- `RealPoly.var` preserves rational evaluation. -/
theorem RealPoly.eval_var (ρ : Nat → Rat) (id : Nat) :
    (RealPoly.var id).eval ρ = ρ id := by
  simp [RealPoly.var, RealPoly.eval, evalPolyTerms, evalMono]
  grind


/-- **Soundness of polynomial normalization**: for every `RealExpr` and every rational assignment
`ρ : Nat → Rat`, evaluating the canonical normal form `RealPoly.ofExpr e` produces the exact same
rational value as `e.eval ρ`. -/
theorem RealPoly.eval_ofExpr (e : RealExpr) (ρ : Nat → Rat) :
    (RealPoly.ofExpr e).eval ρ = e.eval ρ := by
  match e with
  | .const q => exact RealPoly.eval_const ρ q
  | .var id => exact RealPoly.eval_var ρ id
  | .neg a =>
    simp only [RealPoly.ofExpr, RealPoly.eval_neg, RealExpr.eval, RealPoly.eval_ofExpr a ρ]
  | .add a b =>
    simp only [RealPoly.ofExpr, RealPoly.eval_add, RealExpr.eval,
      RealPoly.eval_ofExpr a ρ, RealPoly.eval_ofExpr b ρ]
  | .sub a b =>
    simp only [RealPoly.ofExpr, RealPoly.eval_sub, RealExpr.eval,
      RealPoly.eval_ofExpr a ρ, RealPoly.eval_ofExpr b ρ]
  | .mul a b =>
    simp only [RealPoly.ofExpr, RealPoly.eval_mul, RealExpr.eval,
      RealPoly.eval_ofExpr a ρ, RealPoly.eval_ofExpr b ρ]
  | .fma a b c =>
    simp only [RealPoly.ofExpr, RealPoly.eval_add, RealPoly.eval_mul, RealExpr.eval,
      RealPoly.eval_ofExpr a ρ, RealPoly.eval_ofExpr b ρ, RealPoly.eval_ofExpr c ρ]
  | .foldSum xs =>
    exact eval_ofSum xs ρ
  | .foldProd xs =>
    exact eval_ofProd xs ρ
where
  eval_ofSum : ∀ (xs : List RealExpr) (ρ : Nat → Rat),
      (RealPoly.ofExpr.ofSum xs).eval ρ = RealExpr.eval.evalSum ρ xs
    | [], _ => by simp [RealPoly.ofExpr.ofSum, RealPoly.zero, RealPoly.eval, evalPolyTerms,
        RealExpr.eval.evalSum]
    | x :: xs, ρ => by
      simp only [RealPoly.ofExpr.ofSum, RealExpr.eval.evalSum, RealPoly.eval_add,
        RealPoly.eval_ofExpr x ρ, eval_ofSum xs ρ]
  eval_ofProd : ∀ (xs : List RealExpr) (ρ : Nat → Rat),
      (RealPoly.ofExpr.ofProd xs).eval ρ = RealExpr.eval.evalProd ρ xs
    | [], ρ => by
      simp only [RealPoly.ofExpr.ofProd, RealExpr.eval.evalProd, RealPoly.eval_const]
    | x :: xs, ρ => by
      simp only [RealPoly.ofExpr.ofProd, RealExpr.eval.evalProd, RealPoly.eval_mul,
        RealPoly.eval_ofExpr x ρ, eval_ofProd xs ρ]


private theorem realPoly_eq_of_beq {p q : RealPoly} (h : (p == q) = true) : p = q := by
  cases p with
  | mk ts1 =>
    cases q with
    | mk ts2 =>
      have ht : (ts1 == ts2) = true := h
      have heq : ts1 = ts2 := beq_iff_eq.mp ht
      rw [heq]


/-- **Soundness of `idealRealEquivB`**: if `idealRealEquivB e1 e2 = true`, then `e1` and `e2`
evaluate to the exact same rational number under every assignment `ρ : Nat → Rat`. -/
theorem idealRealEquivB_sound {e1 e2 : RealExpr} (h : idealRealEquivB e1 e2 = true) :
    ∀ ρ : Nat → Rat, e1.eval ρ = e2.eval ρ := by
  intro ρ
  have hp : RealPoly.ofExpr e1 = RealPoly.ofExpr e2 := realPoly_eq_of_beq h
  rw [← RealPoly.eval_ofExpr e1 ρ, ← RealPoly.eval_ofExpr e2 ρ, hp]


end AIRLean.Prove
