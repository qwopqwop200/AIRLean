import AIRLean.Prove.IdealReal
import AIRLean.Prove.RealBridge
import AIRLean.Prove.DualAdDefs

/-!
# Verified Forward-Mode Dual-Number AD Adjoint Equivalence Checker (`Prove/DualAd.lean`)

Provides a pure-Lean symbolic forward-mode automatic differentiation engine (`dExpr`) and an
adjoint inner-product equivalence checker (`checkAdjointEquiv`) that proves:
  `⟨v, J(x) · u⟩ = ⟨J(x)^T · v, u⟩`
by lowering both sides into canonical `ExpPoly` (`AIRLean.Prove.RealBridge`) and verifying
exact rational/exponential-field identity (with verified denominator clearing for `inv` factors).

**CRITICAL TIER SEPARATION**: All verification here belongs strictly to opt-in
`EquivTier.idealReal` (`dualAd_tier_ne_bitExact`) and is NEVER conflated with IEEE-754
`EquivTier.bitExact`.

## Headline theorems
* `dualAd_tier_ne_bitExact` — `EquivTier.idealReal ≠ EquivTier.bitExact`
* `dExpr_linear` — exact linearity of `dExpr` under addition and scalar multiplication
* `dExpr_product_rule` — exact Leibniz product rule for `dExpr (mul a b)`
* `dExpr_chain_exp` / `dExpr_chain_inv` — exact chain rules for `exp` and `inv`
* `checkAdjointEquiv_sound` — `checkAdjointEquiv fwd bwd = true` proves
  `innerProd v (JVP fwd) = innerProd (VJP bwd) u` for all valid `DualEnv`
* Verified backward-kernel templates: `linear_adjoint_verified`, `quadratic_adjoint_verified`,
  `rmsnorm_adjoint_verified`, `swiglu_adjoint_verified`, `softmax_adjoint_verified`
-/

namespace AIRLean.Prove.DualAd

open AIRLean.Prove
open AIRLean.Prove.RealBridge

/-- Explicit tier-separation theorem: Dual-AD equivalence is strictly `EquivTier.idealReal`,
never `EquivTier.bitExact`. -/
theorem dualAd_tier_ne_bitExact : EquivTier.idealReal ≠ EquivTier.bitExact :=
  idealReal_never_bitExact

/-! ## Differentiable expression AST (`AdExpr`) and Dual-Number semantics -/


/-- **Linearity of `dExpr`**: `dExpr` is strictly linear under scalar multiplication and addition. -/
theorem dExpr_linear (c1 c2 : Rat) (a b : AdExpr) (env : DualEnv) :
    (dExpr (.add (.scale c1 a) (.scale c2 b))).eval env =
    c1 * (dExpr a).eval env + c2 * (dExpr b).eval env := by
  simp [dExpr, AdExpr.eval]

/-- **Leibniz product rule for `dExpr`**: `d(a * b) = da * b + a * db`. -/
theorem dExpr_product_rule (a b : AdExpr) (env : DualEnv) :
    (dExpr (.mul a b)).eval env =
    (dExpr a).eval env * b.eval env + a.eval env * (dExpr b).eval env := by
  simp [dExpr, AdExpr.eval]

/-- **Chain rule for `exp`**: `d(exp(a)) = exp(a) * da`. -/
theorem dExpr_chain_exp (a : AdExpr) (env : DualEnv) :
    (dExpr (.exp a)).eval env = env.expFn (a.eval env) * (dExpr a).eval env := by
  simp [dExpr, AdExpr.eval]

/-- **Chain rule for `inv`**: `d(1/a) = -(da * (1/a)^2)`. -/
theorem dExpr_chain_inv (a : AdExpr) (env : DualEnv) :
    (dExpr (.inv a)).eval env = -((dExpr a).eval env * ((a.eval env)⁻¹ * (a.eval env)⁻¹)) := by
  simp [dExpr, AdExpr.eval]

/-- **FMA derivative rule**: `d(fma(a, b, c)) = da * b + a * db + dc`. -/
theorem dExpr_fma (a b c : AdExpr) (env : DualEnv) :
    (dExpr (.fma a b c)).eval env =
    (dExpr a).eval env * b.eval env + a.eval env * (dExpr b).eval env + (dExpr c).eval env := by
  simp [dExpr, AdExpr.eval]


/-! ## Soundness proofs -/

/-- Base `ExpEnv` without nested atoms for `DualEnv`. -/
def DualEnv.toExpEnvPlain (env : DualEnv) : ExpEnv where
  varVal k :=
    match k % 4 with
    | 0 => env.x (k / 4)
    | 1 => env.u (k / 4)
    | 2 => env.v (k / 4)
    | _ => env.p (k / 4)
  atomVal _ := 0
  expFn := env.expFn
  exp2Fn _ := 1
  rsqrtFn := env.rsqrtFn
  exp_zero := env.exp_zero
  exp_add := env.exp_add
  exp2_zero := rfl
  exp2_add _ _ := by simp

/-- Build the `ExpEnv` corresponding to `env : DualEnv` and an `InvTable` `tbl`. -/
def DualEnv.toExpEnv (env : DualEnv) (tbl : InvTable) : ExpEnv where
  varVal k :=
    match k % 4 with
    | 0 => env.x (k / 4)
    | 1 => env.u (k / 4)
    | 2 => env.v (k / 4)
    | _ => env.p (k / 4)
  atomVal aid :=
    match tbl.entries.find? (fun kv => kv.2 == aid) with
    | some (p, _) => (p.eval env.toExpEnvPlain)⁻¹
    | none => 0
  expFn := env.expFn
  exp2Fn _ := 1
  rsqrtFn := env.rsqrtFn
  exp_zero := env.exp_zero
  exp_add := env.exp_add
  exp2_zero := rfl
  exp2_add _ _ := by simp

/-- Predicate that an `ExpEnv` agrees with `DualEnv` on variables/transcendentals and maps
every interned `(p, aid)` in `tbl.entries` to `(p.eval expEnv)⁻¹`. -/
def EnvConsistent (env : DualEnv) (expEnv : ExpEnv) (tbl : InvTable) : Prop :=
  (∀ id, expEnv.varVal (encVar id) = env.x id) ∧
  (∀ id, expEnv.varVal (encDVar id) = env.u id) ∧
  (∀ id, expEnv.varVal (encCotan id) = env.v id) ∧
  (∀ id, expEnv.varVal (encParam id) = env.p id) ∧
  expEnv.expFn = env.expFn ∧
  expEnv.rsqrtFn = env.rsqrtFn ∧
  (∀ p aid, (p, aid) ∈ tbl.entries → expEnv.atomVal aid = (p.eval expEnv)⁻¹)

/-- All interned denominators in `tbl` evaluate to nonzero rationals under `expEnv`. -/
def AllDenomsNonzero (expEnv : ExpEnv) (tbl : InvTable) : Prop :=
  ∀ p aid, (p, aid) ∈ tbl.entries → p.eval expEnv ≠ 0

private theorem invTable_intern_subset {tbl tbl' : InvTable} {p : ExpPoly} {aid : Nat}
    (h : tbl.intern p = (aid, tbl')) :
    (∀ x ∈ tbl.entries, x ∈ tbl'.entries) ∧ (p, aid) ∈ tbl'.entries := by
  unfold InvTable.intern at h
  cases hf : tbl.entries.find? (fun kv => kv.1 == p) with
  | some kv =>
    simp only [hf, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    have hmem := List.mem_of_find?_eq_some hf
    have hbeq : (kv.1 == p) = true := by simpa using List.find?_some hf
    have heq : kv.1 = p := ExpPoly.eq_of_beq hbeq
    rw [← heq]
    exact ⟨fun _ hx => hx, hmem⟩
  | none =>
    simp only [hf, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨fun _ hx => List.mem_append_left _ hx, List.mem_append_right _ (List.mem_cons_self ..)⟩

private theorem lowerAd_entries_mono :
    ∀ (e : AdExpr) (tbl tbl' : InvTable) (out : ExpRealExpr),
      lowerAd tbl e = (out, tbl') → ∀ x ∈ tbl.entries, x ∈ tbl'.entries := by
  intro e
  match e with
  | .const _ | .var _ | .dvar _ | .cotan _ | .param _ =>
    intro tbl tbl' out h x hx
    simp only [lowerAd, Prod.mk.injEq] at h
    rw [← h.2]; exact hx
  | .neg a | .scale _ a | .exp a | .rsqrt a =>
    intro tbl tbl' out h x hx
    simp only [lowerAd] at h
    have heq := (Prod.mk.inj h).2
    rw [← heq]
    exact lowerAd_entries_mono a tbl _ _ rfl x hx
  | .add a b | .sub a b | .mul a b =>
    intro tbl tbl' out h x hx
    simp only [lowerAd] at h
    have heq := (Prod.mk.inj h).2
    rw [← heq]
    exact lowerAd_entries_mono b _ _ _ rfl x (lowerAd_entries_mono a tbl _ _ rfl x hx)
  | .fma a b c =>
    intro tbl tbl' out h x hx
    simp only [lowerAd] at h
    have heq := (Prod.mk.inj h).2
    rw [← heq]
    exact lowerAd_entries_mono c _ _ _ rfl x
      (lowerAd_entries_mono b _ _ _ rfl x (lowerAd_entries_mono a tbl _ _ rfl x hx))
  | .inv a =>
    intro tbl tbl' out h x hx
    simp only [lowerAd] at h
    have heq := (Prod.mk.inj h).2
    rw [← heq]
    have h1 := lowerAd_entries_mono a tbl _ _ rfl x hx
    exact (invTable_intern_subset rfl).1 x h1
  | .foldSum xs =>
    intro tbl tbl' out h x hx
    simp only [lowerAd] at h
    have heq := (Prod.mk.inj h).2
    rw [← heq]
    exact lowerList_entries_mono xs tbl _ _ rfl x hx
where
  lowerList_entries_mono : ∀ (xs : List AdExpr) (tbl tbl' : InvTable) (out : List ExpRealExpr),
      lowerAd.lowerList tbl xs = (out, tbl') → ∀ x ∈ tbl.entries, x ∈ tbl'.entries
    | [], tbl, tbl', out, h, x, hx => by
      simp only [lowerAd.lowerList, Prod.mk.injEq] at h
      rw [← h.2]; exact hx
    | a :: as, tbl, tbl', out, h, x, hx => by
      simp only [lowerAd.lowerList] at h
      have heq := (Prod.mk.inj h).2
      rw [← heq]
      exact lowerList_entries_mono as _ _ _ rfl x (lowerAd_entries_mono a tbl _ _ rfl x hx)

private theorem envConsistent_mono {env : DualEnv} {expEnv : ExpEnv} {t1 t2 : InvTable}
    (hsub : ∀ x ∈ t1.entries, x ∈ t2.entries)
    (hc : EnvConsistent env expEnv t2) :
    EnvConsistent env expEnv t1 := by
  rcases hc with ⟨h1, h2, h3, h4, h5, h6, h7⟩
  exact ⟨h1, h2, h3, h4, h5, h6, fun p aid hm => h7 p aid (hsub _ hm)⟩

private theorem lowerAd_eval_sound (env : DualEnv) (expEnv : ExpEnv) :
    ∀ (e : AdExpr) (tbl tbl' : InvTable) (out : ExpRealExpr),
      lowerAd tbl e = (out, tbl') →
      EnvConsistent env expEnv tbl' →
      out.eval expEnv = e.eval env := by
  intro e
  match e with
  | .const q =>
    intro tbl tbl' out h _
    simp only [lowerAd, Prod.mk.injEq] at h
    rw [← h.1]; rfl
  | .var id =>
    intro tbl tbl' out h hc
    simp only [lowerAd, Prod.mk.injEq] at h
    rw [← h.1]; exact hc.1 id
  | .dvar id =>
    intro tbl tbl' out h hc
    simp only [lowerAd, Prod.mk.injEq] at h
    rw [← h.1]; exact hc.2.1 id
  | .cotan id =>
    intro tbl tbl' out h hc
    simp only [lowerAd, Prod.mk.injEq] at h
    rw [← h.1]; exact hc.2.2.1 id
  | .param id =>
    intro tbl tbl' out h hc
    simp only [lowerAd, Prod.mk.injEq] at h
    rw [← h.1]; exact hc.2.2.2.1 id
  | .neg a =>
    intro tbl tbl' out h hc
    simp only [lowerAd, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp only [ExpRealExpr.eval, AdExpr.eval, lowerAd_eval_sound env expEnv a tbl _ _ rfl hc]
  | .scale c a =>
    intro tbl tbl' out h hc
    simp only [lowerAd, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp only [ExpRealExpr.eval, AdExpr.eval, lowerAd_eval_sound env expEnv a tbl _ _ rfl hc]
  | .add a b =>
    intro tbl tbl' out h hc
    simp only [lowerAd, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    have hc1 := envConsistent_mono (lowerAd_entries_mono b _ _ _ rfl) hc
    simp only [ExpRealExpr.eval, AdExpr.eval,
      lowerAd_eval_sound env expEnv a tbl _ _ rfl hc1,
      lowerAd_eval_sound env expEnv b _ _ _ rfl hc]
  | .sub a b =>
    intro tbl tbl' out h hc
    simp only [lowerAd, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    have hc1 := envConsistent_mono (lowerAd_entries_mono b _ _ _ rfl) hc
    simp only [ExpRealExpr.eval, AdExpr.eval,
      lowerAd_eval_sound env expEnv a tbl _ _ rfl hc1,
      lowerAd_eval_sound env expEnv b _ _ _ rfl hc]
  | .mul a b =>
    intro tbl tbl' out h hc
    simp only [lowerAd, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    have hc1 := envConsistent_mono (lowerAd_entries_mono b _ _ _ rfl) hc
    simp only [ExpRealExpr.eval, AdExpr.eval,
      lowerAd_eval_sound env expEnv a tbl _ _ rfl hc1,
      lowerAd_eval_sound env expEnv b _ _ _ rfl hc]
  | .fma a b c =>
    intro tbl tbl' out h hc
    simp only [lowerAd, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    have hc2 := envConsistent_mono (lowerAd_entries_mono c _ _ _ rfl) hc
    have hc1 := envConsistent_mono (lowerAd_entries_mono b _ _ _ rfl) hc2
    simp only [ExpRealExpr.eval, AdExpr.eval,
      lowerAd_eval_sound env expEnv a tbl _ _ rfl hc1,
      lowerAd_eval_sound env expEnv b _ _ _ rfl hc2,
      lowerAd_eval_sound env expEnv c _ _ _ rfl hc]
  | .inv a =>
    intro tbl tbl' out h hc
    simp only [lowerAd, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    have hintern := invTable_intern_subset
      (tbl := (lowerAd tbl a).2) (p := ExpPoly.ofExpr (lowerAd tbl a).1)
      (aid := ((lowerAd tbl a).2.intern (ExpPoly.ofExpr (lowerAd tbl a).1)).1)
      (tbl' := ((lowerAd tbl a).2.intern (ExpPoly.ofExpr (lowerAd tbl a).1)).2) rfl
    have hc1 := envConsistent_mono hintern.1 hc
    have ha := lowerAd_eval_sound env expEnv a tbl _ _ rfl hc1
    have hatom := hc.2.2.2.2.2.2 _ _ hintern.2
    simp only [ExpRealExpr.eval, AdExpr.eval]
    rw [hatom, ExpPoly.eval_ofExpr, ha]
  | .exp a =>
    intro tbl tbl' out h hc
    simp only [lowerAd, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp only [ExpRealExpr.eval, AdExpr.eval, hc.2.2.2.2.1,
      lowerAd_eval_sound env expEnv a tbl _ _ rfl hc]
  | .rsqrt a =>
    intro tbl tbl' out h hc
    simp only [lowerAd, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp only [ExpRealExpr.eval, AdExpr.eval, hc.2.2.2.2.2.1,
      lowerAd_eval_sound env expEnv a tbl _ _ rfl hc]
  | .foldSum xs =>
    intro tbl tbl' out h hc
    simp only [lowerAd, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact lowerList_eval_sound env expEnv xs tbl _ _ rfl hc
where
  lowerList_eval_sound (env : DualEnv) (expEnv : ExpEnv) :
      ∀ (xs : List AdExpr) (tbl tbl' : InvTable) (out : List ExpRealExpr),
        lowerAd.lowerList tbl xs = (out, tbl') →
        EnvConsistent env expEnv tbl' →
        ExpRealExpr.eval.evalSum expEnv out = AdExpr.eval.evalSum env xs
    | [], tbl, tbl', out, h, _ => by
      simp only [lowerAd.lowerList, Prod.mk.injEq] at h
      rw [← h.1]; rfl
    | a :: as, tbl, tbl', out, h, hc => by
      simp only [lowerAd.lowerList, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have hc1 := envConsistent_mono (lowerAd_entries_mono.lowerList_entries_mono as _ _ _ rfl) hc
      simp only [ExpRealExpr.eval.evalSum, AdExpr.eval.evalSum,
        lowerAd_eval_sound env expEnv a tbl _ _ rfl hc1,
        lowerList_eval_sound env expEnv as _ _ _ rfl hc]

private theorem polyPow_eval (env : ExpEnv) (d : ExpPoly) :
    ∀ n : Nat, (polyPow d n).eval env = (d.eval env) ^ n
  | 0 => by simp [polyPow, ExpPoly.eval_const]
  | n + 1 => by
    simp only [polyPow, ExpPoly.eval_mul, polyPow_eval env d n, Rat.pow_succ]
    grind

private theorem evalMono_removeAtom (f : Nat → Rat) (aid : Nat) :
    ∀ xs : List Nat,
      evalMono f xs = (f aid) ^ (countAtom aid xs) * evalMono f (removeAtom aid xs)
  | [] => by simp [evalMono, countAtom, removeAtom]
  | x :: xs => by
    simp only [evalMono, countAtom, removeAtom]
    by_cases h : (x == aid) = true
    · have hxeq : x = aid := beq_iff_eq.mp h
      subst hxeq
      simp only [h, ↓reduceIte]
      rw [evalMono_removeAtom f x xs]
      have hpow : f x ^ (1 + countAtom x xs) = f x * f x ^ countAtom x xs := by
        rw [Nat.add_comm, Rat.pow_succ]; grind
      rw [hpow]; grind
    · simp only [h, Bool.false_eq_true, ↓reduceIte, evalMono]
      rw [evalMono_removeAtom f aid xs]
      have h0 : 0 + countAtom aid xs = countAtom aid xs := Nat.zero_add _
      rw [h0]; grind

private theorem pow_mul_inv_pow {r : Rat} (hr : r ≠ 0) :
    ∀ k : Nat, r ^ k * (r⁻¹) ^ k = 1
  | 0 => by simp
  | k + 1 => by
    rw [Rat.pow_succ, Rat.pow_succ]
    have ih := pow_mul_inv_pow hr k
    calc r ^ k * r * ((r⁻¹) ^ k * r⁻¹)
        = (r ^ k * (r⁻¹) ^ k) * (r * r⁻¹) := by grind
      _ = 1 * 1 := by rw [ih, Rat.mul_inv_cancel r hr]
      _ = 1 := by simp

private theorem pow_add_rat (r : Rat) (a b : Nat) :
    r ^ (a + b) = r ^ a * r ^ b := by
  induction b with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, Rat.pow_succ, Rat.pow_succ, ih]
    grind

private theorem clearAtomTerms_eval (env : ExpEnv) (aid : Nat) (d : ExpPoly) (deg : Nat)
    (hd : d.eval env ≠ 0) (ha : env.atomVal aid = (d.eval env)⁻¹) :
    ∀ (ts : ExpTerms), maxAtomDegTerms aid ts ≤ deg →
      (clearAtomTerms aid d deg ts).eval env = (d.eval env) ^ deg * ts.eval env
  | .nil, _ => by simp [clearAtomTerms, ExpPoly.eval_zero, ExpTerms.eval]
  | .cons (.mk vs ats ea e2a rs) c rest, hdeg => by
    simp only [maxAtomDegTerms] at hdeg
    have hk : countAtom aid ats ≤ deg := Nat.le_trans (Nat.le_max_left ..) hdeg
    have hrest : maxAtomDegTerms aid rest ≤ deg := Nat.le_trans (Nat.le_max_right ..) hdeg
    simp only [clearAtomTerms, ExpPoly.eval_add, ExpPoly.eval_mul, polyPow_eval,
      clearAtomTerms_eval env aid d deg hd ha rest hrest, ExpPoly.eval, ExpTerms.eval, ExpMono.eval]
    rw [evalMono_removeAtom env.atomVal aid ats, ha]
    have hsplit : deg = (deg - countAtom aid ats) + countAtom aid ats := (Nat.sub_add_cancel hk).symm
    have hcancel : (d.eval env) ^ deg * ((d.eval env)⁻¹) ^ (countAtom aid ats) =
        (d.eval env) ^ (deg - countAtom aid ats) := by
      have h1 : (d.eval env) ^ deg =
          (d.eval env) ^ (deg - countAtom aid ats) * (d.eval env) ^ (countAtom aid ats) := by
        rw [← pow_add_rat, ← hsplit]
      calc (d.eval env) ^ deg * ((d.eval env)⁻¹) ^ (countAtom aid ats)
          = (d.eval env) ^ (deg - countAtom aid ats) * (d.eval env) ^ (countAtom aid ats) *
            ((d.eval env)⁻¹) ^ (countAtom aid ats) := by rw [h1]
        _ = (d.eval env) ^ (deg - countAtom aid ats) *
            ((d.eval env) ^ (countAtom aid ats) * ((d.eval env)⁻¹) ^ (countAtom aid ats)) := by grind
        _ = (d.eval env) ^ (deg - countAtom aid ats) * 1 := by rw [pow_mul_inv_pow hd]
        _ = (d.eval env) ^ (deg - countAtom aid ats) := by grind
    have hterm :
        c * (evalMono env.varVal vs * evalMono env.atomVal (removeAtom aid ats) *
          env.expFn (ea.eval env) * env.exp2Fn (e2a.eval env) * rs.eval env) *
          (d.eval env) ^ (deg - countAtom aid ats) =
        (d.eval env) ^ deg *
          (c * (evalMono env.varVal vs *
            ((d.eval env)⁻¹ ^ countAtom aid ats * evalMono env.atomVal (removeAtom aid ats)) *
            env.expFn (ea.eval env) * env.exp2Fn (e2a.eval env) * rs.eval env)) := by
      calc c * (evalMono env.varVal vs * evalMono env.atomVal (removeAtom aid ats) *
            env.expFn (ea.eval env) * env.exp2Fn (e2a.eval env) * rs.eval env) *
            (d.eval env) ^ (deg - countAtom aid ats)
          = c * (evalMono env.varVal vs * evalMono env.atomVal (removeAtom aid ats) *
            env.expFn (ea.eval env) * env.exp2Fn (e2a.eval env) * rs.eval env) *
            ((d.eval env) ^ deg * ((d.eval env)⁻¹) ^ countAtom aid ats) := by rw [hcancel]
        _ = (d.eval env) ^ deg *
            (c * (evalMono env.varVal vs *
              ((d.eval env)⁻¹ ^ countAtom aid ats * evalMono env.atomVal (removeAtom aid ats)) *
              env.expFn (ea.eval env) * env.exp2Fn (e2a.eval env) * rs.eval env)) := by grind
    grind

private theorem rat_pow_ne_zero {r : Rat} (hr : r ≠ 0) : ∀ n : Nat, r ^ n ≠ 0
  | 0 => by simp
  | n + 1 => by
    rw [Rat.pow_succ]
    intro h
    have ih := rat_pow_ne_zero hr n
    have hmul := congrArg (fun t => t * r⁻¹) h
    rw [Rat.mul_assoc, Rat.mul_inv_cancel r hr, Rat.mul_one, Rat.zero_mul] at hmul
    exact ih hmul

private theorem clearAtom_zero_imp (env : ExpEnv) (aid : Nat) (d p : ExpPoly)
    (hd : d.eval env ≠ 0) (ha : env.atomVal aid = (d.eval env)⁻¹)
    (h0 : (clearAtom aid d p).eval env = 0) :
    p.eval env = 0 := by
  unfold clearAtom at h0
  dsimp only at h0
  split at h0
  · exact h0
  · cases p with
    | mk ts =>
      rw [clearAtomTerms_eval env aid d (maxAtomDeg aid (.mk ts)) hd ha ts (Nat.le_refl _)] at h0
      have hpow : (d.eval env) ^ maxAtomDeg aid (.mk ts) ≠ 0 := rat_pow_ne_zero hd _
      have hinv := congrArg (fun t => ((d.eval env) ^ maxAtomDeg aid (.mk ts))⁻¹ * t) h0
      rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ hpow, Rat.one_mul, Rat.mul_zero] at hinv
      exact hinv

private theorem clearAllInvs_zero_imp (env : ExpEnv) :
    ∀ (entries : List (ExpPoly × Nat)) (p : ExpPoly),
      (∀ d aid, (d, aid) ∈ entries → d.eval env ≠ 0 ∧ env.atomVal aid = (d.eval env)⁻¹) →
      (clearAllInvs entries p).eval env = 0 →
      p.eval env = 0
  | [], p, _, h0 => h0
  | (d, aid) :: rest, p, hvalid, h0 => by
    simp only [clearAllInvs, List.foldl_cons] at h0
    have hrest : ∀ d' aid', (d', aid') ∈ rest → d'.eval env ≠ 0 ∧ env.atomVal aid' = (d'.eval env)⁻¹ :=
      fun d' aid' hm => hvalid d' aid' (List.mem_cons_of_mem _ hm)
    have hstep := clearAllInvs_zero_imp env rest (clearAtom aid d p) hrest h0
    have ⟨hd, ha⟩ := hvalid d aid (List.mem_cons_self ..)
    exact clearAtom_zero_imp env aid d p hd ha hstep

private theorem innerExpr_eval (env : DualEnv) :
    ∀ (as bs : List AdExpr),
      (innerExpr as bs).eval env = innerRat (as.map (AdExpr.eval env)) (bs.map (AdExpr.eval env))
  | [], _ => rfl
  | _ :: _, [] => rfl
  | a :: as, b :: bs => by
    simp only [innerExpr, AdExpr.eval, List.map_cons, innerRat, innerExpr_eval env as bs]

/-- **Soundness of `checkAdjointEquiv`**: if `checkAdjointEquiv fwd bwd = true`, then for EVERY
`DualEnv` and consistent `ExpEnv` with nonzero `inv` denominators, the forward JVP inner product
equals the reverse VJP inner product:
  `⟨v, J(x)·u⟩ = ⟨J(x)^T·v, u⟩`. -/
theorem checkAdjointEquiv_sound {fwd bwd : List AdExpr}
    (hchk : checkAdjointEquiv fwd bwd = true)
    (env : DualEnv) (expEnv : ExpEnv)
    (hc : EnvConsistent env expEnv
      (lowerAd (lowerAd {} (innerExpr (cotanVec fwd.length) (fwd.map dExpr))).2
        (innerExpr bwd (dvarVec bwd.length))).2)
    (hnz : AllDenomsNonzero expEnv
      (lowerAd (lowerAd {} (innerExpr (cotanVec fwd.length) (fwd.map dExpr))).2
        (innerExpr bwd (dvarVec bwd.length))).2) :
    innerRat ((cotanVec fwd.length).map (AdExpr.eval env))
             ((fwd.map dExpr).map (AdExpr.eval env)) =
    innerRat (bwd.map (AdExpr.eval env))
             ((dvarVec bwd.length).map (AdExpr.eval env)) := by
  let lhsAd := innerExpr (cotanVec fwd.length) (fwd.map dExpr)
  let rhsAd := innerExpr bwd (dvarVec bwd.length)
  let p1 := lowerAd {} lhsAd
  let p2 := lowerAd p1.2 rhsAd
  unfold checkAdjointEquiv at hchk
  dsimp only at hchk
  have hsub1 : ∀ x ∈ p1.2.entries, x ∈ p2.2.entries :=
    lowerAd_entries_mono rhsAd p1.2 p2.2 p2.1 rfl
  have hc1 : EnvConsistent env expEnv p1.2 := envConsistent_mono hsub1 hc
  have hlhs : p1.1.eval expEnv = lhsAd.eval env :=
    lowerAd_eval_sound env expEnv lhsAd {} p1.2 p1.1 rfl hc1
  have hrhs : p2.1.eval expEnv = rhsAd.eval env :=
    lowerAd_eval_sound env expEnv rhsAd p1.2 p2.2 p2.1 rfl hc
  have hdiff0 : ((ExpPoly.ofExpr p1.1).sub (ExpPoly.ofExpr p2.1)).eval expEnv = 0 := by
    split at hchk
    · rename_i heq
      have hpoly : (ExpPoly.ofExpr p1.1).sub (ExpPoly.ofExpr p2.1) = ExpPoly.zero :=
        ExpPoly.eq_of_beq heq
      rw [hpoly]; rfl
    · have hpoly : clearAllInvs p2.2.entries ((ExpPoly.ofExpr p1.1).sub (ExpPoly.ofExpr p2.1)) =
          ExpPoly.zero := ExpPoly.eq_of_beq hchk
      have hcl0 : (clearAllInvs p2.2.entries ((ExpPoly.ofExpr p1.1).sub (ExpPoly.ofExpr p2.1))).eval expEnv = 0 := by
        rw [hpoly]; rfl
      refine clearAllInvs_zero_imp expEnv p2.2.entries _ ?_ hcl0
      intro d aid hm
      exact ⟨hnz d aid hm, hc.2.2.2.2.2.2 d aid hm⟩
  rw [ExpPoly.eval_sub, ExpPoly.eval_ofExpr, ExpPoly.eval_ofExpr, hlhs, hrhs] at hdiff0
  have heq : lhsAd.eval env = rhsAd.eval env := by grind
  rw [← innerExpr_eval env (cotanVec fwd.length) (fwd.map dExpr),
      ← innerExpr_eval env bwd (dvarVec bwd.length)]
  exact heq

/-! ## Concrete verified backward-kernel templates (Linear, Quadratic, RMSNorm, SwiGLU, Softmax) -/

/-- Exact semantic adjoint identity `⟨v, J(x)·u⟩ = ⟨J(x)^T·v, u⟩` under `env : DualEnv`. -/
def AdjointHolds (fwd bwd : List AdExpr) (env : DualEnv) : Prop :=
  innerRat ((cotanVec fwd.length).map (AdExpr.eval env))
           ((fwd.map dExpr).map (AdExpr.eval env)) =
  innerRat (bwd.map (AdExpr.eval env))
           ((dvarVec bwd.length).map (AdExpr.eval env))

private theorem list_range_2 : List.range 2 = [0, 1] := rfl
private theorem list_range_3 : List.range 3 = [0, 1, 2] := rfl


theorem linear_adjoint_verified (env : DualEnv) : AdjointHolds linearFwd linearBwd env := by
  simp [AdjointHolds, linearFwd, linearBwd, cotanVec, dvarVec, list_range_3, dExpr, innerRat,
    AdExpr.eval]
  grind


theorem quadratic_adjoint_verified (env : DualEnv) : AdjointHolds quadraticFwd quadraticBwd env := by
  simp [AdjointHolds, quadraticFwd, quadraticBwd, cotanVec, dvarVec, dExpr, innerRat, AdExpr.eval]
  grind


theorem rmsnorm_adjoint_verified (env : DualEnv) : AdjointHolds rmsnormFwd rmsnormBwd env := by
  simp [AdjointHolds, rmsnormFwd, rmsnormBwd, rmsnormR, cotanVec, dvarVec, list_range_2, dExpr,
    innerRat, AdExpr.eval]
  grind


theorem rmsnorm_buggy_refuted : ∃ env : DualEnv, ¬ AdjointHolds rmsnormFwd rmsnormBwdBuggy env := by
  refine ⟨{
    x := fun _ => 1
    u := fun _ => 1
    v := fun _ => 1
    p := fun _ => 1
    expFn := fun _ => 1
    rsqrtFn := fun _ => 1
    exp_zero := rfl
    exp_add := fun _ _ => by simp
  }, ?_⟩
  simp [AdjointHolds, rmsnormFwd, rmsnormBwdBuggy, rmsnormR, cotanVec, dvarVec, list_range_2,
    dExpr, innerRat, AdExpr.eval]
  grind


theorem swiglu_adjoint_verified (env : DualEnv)
    (hne : 1 + env.expFn (-env.x 0) ≠ 0) :
    AdjointHolds swigluFwd swigluBwd env := by
  have hinv : (1 + env.expFn (-env.x 0)) * (1 + env.expFn (-env.x 0))⁻¹ = 1 :=
    Rat.mul_inv_cancel _ hne
  simp [AdjointHolds, swigluFwd, swigluBwd, swigluSig, cotanVec, dvarVec, list_range_2, dExpr,
    innerRat, AdExpr.eval]
  grind


theorem softmax_adjoint_verified (env : DualEnv) : AdjointHolds softmaxFwd softmaxBwd env := by
  simp [AdjointHolds, softmaxFwd, softmaxBwd, softmaxP0, softmaxP1, softmaxInvS, cotanVec,
    dvarVec, list_range_2, dExpr, innerRat, AdExpr.eval]
  grind

end AIRLean.Prove.DualAd
