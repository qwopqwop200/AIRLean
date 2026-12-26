import AIRLean.Prove.IdealRealDefs

/-! Soundness proofs for opt-in `ideal_real` rational polynomial equivalence (`IdealRealDefs`). -/

namespace AIRLean.Prove

theorem idealReal_never_bitExact : EquivTier.idealReal ≠ EquivTier.bitExact := fun h => nomatch h

private theorem monoCmp_eq_iff : ∀ (m1 m2 : List Nat), monoCmp m1 m2 = .eq → m1 = m2
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by simp [monoCmp] at h
  | x :: xs, y :: ys, h => by
    unfold monoCmp at h
    cases hc : compare x y with
    | lt | gt => simp [hc] at h
    | eq =>
      simp only [hc] at h
      have hxy : x = y := by simp only [Ord.compare, compareOfLessAndEq] at hc; split at hc; cases hc; split at hc; assumption; cases hc
      rw [hxy, monoCmp_eq_iff xs ys h]

private theorem evalMono_mulMono (ρ : Nat → Rat) : ∀ (xs ys : List Nat), evalMono ρ (mulMono xs ys) = evalMono ρ xs * evalMono ρ ys
  | [], _ | _ :: _, [] => by simp [mulMono, evalMono]
  | x :: xs, y :: ys => by
    unfold mulMono; split
    · simp only [evalMono]; rw [evalMono_mulMono ρ xs (y :: ys)]; simp only [evalMono]; grind
    · simp only [evalMono]; rw [evalMono_mulMono ρ (x :: xs) ys]; simp only [evalMono]; grind

private theorem evalPolyTerms_addPolyTerms (ρ : Nat → Rat) :
    ∀ (xs ys : List (List Nat × Rat)), evalPolyTerms ρ (addPolyTerms xs ys) = evalPolyTerms ρ xs + evalPolyTerms ρ ys
  | [], _ | _ :: _, [] => by simp [addPolyTerms, evalPolyTerms]; grind
  | (m1, c1) :: xs, (m2, c2) :: ys => by
    unfold addPolyTerms
    cases hcmp : monoCmp m1 m2 with
    | lt => simp only [evalPolyTerms]; rw [evalPolyTerms_addPolyTerms ρ xs ((m2, c2) :: ys)]; simp only [evalPolyTerms]; grind
    | gt => simp only [evalPolyTerms]; rw [evalPolyTerms_addPolyTerms ρ ((m1, c1) :: xs) ys]; simp only [evalPolyTerms]; grind
    | eq =>
      obtain rfl := monoCmp_eq_iff m1 m2 hcmp; dsimp only; split
      · rename_i hzero; have : c1 + c2 = 0 := beq_iff_eq.mp hzero
        rw [evalPolyTerms_addPolyTerms ρ xs ys]; simp only [evalPolyTerms]; grind
      · simp only [evalPolyTerms]; rw [evalPolyTerms_addPolyTerms ρ xs ys]; grind

private theorem evalPolyTerms_negPolyTerms (ρ : Nat → Rat) :
    ∀ (xs : List (List Nat × Rat)), evalPolyTerms ρ (negPolyTerms xs) = -(evalPolyTerms ρ xs)
  | [] => by simp [negPolyTerms, evalPolyTerms]
  | (_, _) :: xs => by simp only [negPolyTerms, List.map_cons, evalPolyTerms]; rw [← negPolyTerms, evalPolyTerms_negPolyTerms ρ xs]; grind

private theorem evalPolyTerms_scale_fold (ρ : Nat → Rat) (m : List Nat) (c : Rat) :
    ∀ (ys acc : List (List Nat × Rat)),
      evalPolyTerms ρ (ys.foldl (fun acc (p : List Nat × Rat) => let c' := c * p.2; if c' == 0 then acc else addPolyTerms acc [(mulMono m p.1, c')]) acc) =
      evalPolyTerms ρ acc + (c * evalMono ρ m) * evalPolyTerms ρ ys
  | [], _ => by simp [evalPolyTerms]; grind
  | (_, c2) :: ys, _ => by
    simp only [List.foldl_cons]; rw [evalPolyTerms_scale_fold ρ m c ys]; split
    · rename_i hzero; have : c * c2 = 0 := beq_iff_eq.mp hzero; simp only [evalPolyTerms]; grind
    · rw [evalPolyTerms_addPolyTerms]; simp only [evalPolyTerms, evalMono_mulMono]; grind

private theorem evalPolyTerms_scalePolyTerms (ρ : Nat → Rat) (m : List Nat) (c : Rat) (ys : List (List Nat × Rat)) :
    evalPolyTerms ρ (scalePolyTerms m c ys) = (c * evalMono ρ m) * evalPolyTerms ρ ys := by
  unfold scalePolyTerms; split
  · rename_i hzero; simp [evalPolyTerms, beq_iff_eq.mp hzero]
  · rw [evalPolyTerms_scale_fold]; simp [evalPolyTerms]; grind

private theorem evalPolyTerms_mul_fold (ρ : Nat → Rat) (ys : List (List Nat × Rat)) :
    ∀ (xs acc : List (List Nat × Rat)),
      evalPolyTerms ρ (xs.foldl (fun acc (p : List Nat × Rat) => addPolyTerms acc (scalePolyTerms p.1 p.2 ys)) acc) =
      evalPolyTerms ρ acc + evalPolyTerms ρ xs * evalPolyTerms ρ ys
  | [], _ => by simp [evalPolyTerms]; grind
  | (_, _) :: xs, _ => by
    simp only [List.foldl_cons]
    rw [evalPolyTerms_mul_fold ρ ys xs, evalPolyTerms_addPolyTerms, evalPolyTerms_scalePolyTerms]
    simp only [evalPolyTerms]; grind

private theorem evalPolyTerms_mulPolyTerms (ρ : Nat → Rat) (xs ys : List (List Nat × Rat)) :
    evalPolyTerms ρ (mulPolyTerms xs ys) = evalPolyTerms ρ xs * evalPolyTerms ρ ys := by
  unfold mulPolyTerms; rw [evalPolyTerms_mul_fold]; simp [evalPolyTerms]; grind

theorem RealPoly.eval_add (ρ : Nat → Rat) (p q : RealPoly) : (p.add q).eval ρ = p.eval ρ + q.eval ρ :=
  evalPolyTerms_addPolyTerms ρ p.terms q.terms

theorem RealPoly.eval_neg (ρ : Nat → Rat) (p : RealPoly) : p.neg.eval ρ = -(p.eval ρ) :=
  evalPolyTerms_negPolyTerms ρ p.terms

theorem RealPoly.eval_sub (ρ : Nat → Rat) (p q : RealPoly) : (p.sub q).eval ρ = p.eval ρ - q.eval ρ := by
  simp only [RealPoly.sub, RealPoly.eval_add, RealPoly.eval_neg]; grind

theorem RealPoly.eval_mul (ρ : Nat → Rat) (p q : RealPoly) : (p.mul q).eval ρ = p.eval ρ * q.eval ρ :=
  evalPolyTerms_mulPolyTerms ρ p.terms q.terms

theorem RealPoly.eval_const (ρ : Nat → Rat) (q : Rat) : (RealPoly.const q).eval ρ = q := by
  unfold RealPoly.const RealPoly.eval; split
  · rename_i hzero; simp [evalPolyTerms, beq_iff_eq.mp hzero]
  · simp [evalPolyTerms, evalMono]; grind

theorem RealPoly.eval_var (ρ : Nat → Rat) (id : Nat) : (RealPoly.var id).eval ρ = ρ id := by
  simp [RealPoly.var, RealPoly.eval, evalPolyTerms, evalMono]; grind

theorem RealPoly.eval_ofExpr (e : RealExpr) (ρ : Nat → Rat) : (RealPoly.ofExpr e).eval ρ = e.eval ρ := by
  match e with
  | .const q => exact RealPoly.eval_const ρ q
  | .var id => exact RealPoly.eval_var ρ id
  | .neg a => simp only [RealPoly.ofExpr, RealPoly.eval_neg, RealExpr.eval, RealPoly.eval_ofExpr a ρ]
  | .add a b => simp only [RealPoly.ofExpr, RealPoly.eval_add, RealExpr.eval, RealPoly.eval_ofExpr a ρ, RealPoly.eval_ofExpr b ρ]
  | .sub a b => simp only [RealPoly.ofExpr, RealPoly.eval_sub, RealExpr.eval, RealPoly.eval_ofExpr a ρ, RealPoly.eval_ofExpr b ρ]
  | .mul a b => simp only [RealPoly.ofExpr, RealPoly.eval_mul, RealExpr.eval, RealPoly.eval_ofExpr a ρ, RealPoly.eval_ofExpr b ρ]
  | .fma a b c => simp only [RealPoly.ofExpr, RealPoly.eval_add, RealPoly.eval_mul, RealExpr.eval, RealPoly.eval_ofExpr a ρ, RealPoly.eval_ofExpr b ρ, RealPoly.eval_ofExpr c ρ]
  | .foldSum xs => exact eval_ofSum xs ρ
  | .foldProd xs => exact eval_ofProd xs ρ
where
  eval_ofSum : ∀ (xs : List RealExpr) (ρ : Nat → Rat), (RealPoly.ofExpr.ofSum xs).eval ρ = RealExpr.eval.evalSum ρ xs
    | [], _ => by simp [RealPoly.ofExpr.ofSum, RealPoly.zero, RealPoly.eval, evalPolyTerms, RealExpr.eval.evalSum]
    | x :: xs, ρ => by simp only [RealPoly.ofExpr.ofSum, RealExpr.eval.evalSum, RealPoly.eval_add, RealPoly.eval_ofExpr x ρ, eval_ofSum xs ρ]
  eval_ofProd : ∀ (xs : List RealExpr) (ρ : Nat → Rat), (RealPoly.ofExpr.ofProd xs).eval ρ = RealExpr.eval.evalProd ρ xs
    | [], ρ => by simp only [RealPoly.ofExpr.ofProd, RealExpr.eval.evalProd, RealPoly.eval_const]
    | x :: xs, ρ => by simp only [RealPoly.ofExpr.ofProd, RealExpr.eval.evalProd, RealPoly.eval_mul, RealPoly.eval_ofExpr x ρ, eval_ofProd xs ρ]

theorem idealRealEquivB_sound {e1 e2 : RealExpr} (h : idealRealEquivB e1 e2 = true) :
    ∀ ρ : Nat → Rat, e1.eval ρ = e2.eval ρ := fun ρ => by
  have hp : RealPoly.ofExpr e1 = RealPoly.ofExpr e2 := by
    cases h1 : RealPoly.ofExpr e1; cases h2 : RealPoly.ofExpr e2
    rw [idealRealEquivB, h1, h2] at h; exact congrArg RealPoly.mk (beq_iff_eq.mp h)
  rw [← RealPoly.eval_ofExpr e1 ρ, ← RealPoly.eval_ofExpr e2 ρ, hp]

end AIRLean.Prove
