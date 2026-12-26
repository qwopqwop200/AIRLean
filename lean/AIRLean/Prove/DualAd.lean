import AIRLean.Prove.IdealReal
import AIRLean.Prove.RealBridge
import AIRLean.Prove.DualAdDefs

namespace AIRLean.Prove.DualAd
open AIRLean.Prove AIRLean.Prove.RealBridge

theorem dualAd_tier_ne_bitExact : EquivTier.idealReal ≠ EquivTier.bitExact := idealReal_never_bitExact

theorem dExpr_linear (c1 c2 : Rat) (a b : AdExpr) (env : DualEnv) :
    (dExpr (.add (.scale c1 a) (.scale c2 b))).eval env = c1 * (dExpr a).eval env + c2 * (dExpr b).eval env := by simp [dExpr, AdExpr.eval]
theorem dExpr_product_rule (a b : AdExpr) (env : DualEnv) :
    (dExpr (.mul a b)).eval env = (dExpr a).eval env * b.eval env + a.eval env * (dExpr b).eval env := by simp [dExpr, AdExpr.eval]
theorem dExpr_chain_exp (a : AdExpr) (env : DualEnv) :
    (dExpr (.exp a)).eval env = env.expFn (a.eval env) * (dExpr a).eval env := by simp [dExpr, AdExpr.eval]
theorem dExpr_chain_inv (a : AdExpr) (env : DualEnv) :
    (dExpr (.inv a)).eval env = -((dExpr a).eval env * ((a.eval env)⁻¹ * (a.eval env)⁻¹)) := by simp [dExpr, AdExpr.eval]
theorem dExpr_fma (a b c : AdExpr) (env : DualEnv) :
    (dExpr (.fma a b c)).eval env = (dExpr a).eval env * b.eval env + a.eval env * (dExpr b).eval env + (dExpr c).eval env := by simp [dExpr, AdExpr.eval]

def DualEnv.toExpEnvPlain (env : DualEnv) : ExpEnv where
  varVal k := match k % 4 with | 0 => env.x (k / 4) | 1 => env.u (k / 4) | 2 => env.v (k / 4) | _ => env.p (k / 4)
  atomVal _ := 0; expFn := env.expFn; exp2Fn _ := 1; rsqrtFn := env.rsqrtFn
  exp_zero := env.exp_zero; exp_add := env.exp_add; exp2_zero := rfl; exp2_add _ _ := by simp

def DualEnv.toExpEnv (env : DualEnv) (tbl : InvTable) : ExpEnv where
  varVal k := match k % 4 with | 0 => env.x (k / 4) | 1 => env.u (k / 4) | 2 => env.v (k / 4) | _ => env.p (k / 4)
  atomVal aid := match tbl.entries.find? (fun kv => kv.2 == aid) with | some (p, _) => (p.eval env.toExpEnvPlain)⁻¹ | none => 0
  expFn := env.expFn; exp2Fn _ := 1; rsqrtFn := env.rsqrtFn
  exp_zero := env.exp_zero; exp_add := env.exp_add; exp2_zero := rfl; exp2_add _ _ := by simp

def EnvConsistent (env : DualEnv) (expEnv : ExpEnv) (tbl : InvTable) : Prop :=
  (∀ id, expEnv.varVal (encVar id) = env.x id) ∧ (∀ id, expEnv.varVal (encDVar id) = env.u id) ∧
  (∀ id, expEnv.varVal (encCotan id) = env.v id) ∧ (∀ id, expEnv.varVal (encParam id) = env.p id) ∧
  expEnv.expFn = env.expFn ∧ expEnv.rsqrtFn = env.rsqrtFn ∧
  (∀ p aid, (p, aid) ∈ tbl.entries → expEnv.atomVal aid = (p.eval expEnv)⁻¹)

def AllDenomsNonzero (expEnv : ExpEnv) (tbl : InvTable) : Prop := ∀ p aid, (p, aid) ∈ tbl.entries → p.eval expEnv ≠ 0

private theorem invTable_intern_subset {tbl tbl' : InvTable} {p : ExpPoly} {aid : Nat} (h : tbl.intern p = (aid, tbl')) :
    (∀ x ∈ tbl.entries, x ∈ tbl'.entries) ∧ (p, aid) ∈ tbl'.entries := by
  unfold InvTable.intern at h; cases hf : tbl.entries.find? (fun kv => kv.1 == p) with
  | some kv =>
    simp only [hf, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
    have hkv : kv.1 = p := ExpPoly.eq_of_beq (by simpa using List.find?_some hf)
    rw [← hkv]; exact ⟨fun _ hx => hx, List.mem_of_find?_eq_some hf⟩
  | none =>
    simp only [hf, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
    exact ⟨fun _ hx => List.mem_append_left _ hx, List.mem_append_right _ (List.mem_cons_self ..)⟩

private theorem lowerAd_entries_mono :
    ∀ (e : AdExpr) (tbl tbl' : InvTable) (out : ExpRealExpr), lowerAd tbl e = (out, tbl') → ∀ x ∈ tbl.entries, x ∈ tbl'.entries
  | .const _, tbl, tbl', out, h, x, hx | .var _, tbl, tbl', out, h, x, hx | .dvar _, tbl, tbl', out, h, x, hx
  | .cotan _, tbl, tbl', out, h, x, hx | .param _, tbl, tbl', out, h, x, hx => by simp only [lowerAd, Prod.mk.injEq] at h; rw [← h.2]; exact hx
  | .neg a, tbl, tbl', out, h, x, hx | .scale _ a, tbl, tbl', out, h, x, hx | .exp a, tbl, tbl', out, h, x, hx | .rsqrt a, tbl, tbl', out, h, x, hx => by
    simp only [lowerAd] at h; rw [← (Prod.mk.inj h).2]; exact lowerAd_entries_mono a tbl _ _ rfl x hx
  | .add a b, tbl, tbl', out, h, x, hx | .sub a b, tbl, tbl', out, h, x, hx | .mul a b, tbl, tbl', out, h, x, hx => by
    simp only [lowerAd] at h; rw [← (Prod.mk.inj h).2]; exact lowerAd_entries_mono b _ _ _ rfl x (lowerAd_entries_mono a tbl _ _ rfl x hx)
  | .fma a b c, tbl, tbl', out, h, x, hx => by
    simp only [lowerAd] at h; rw [← (Prod.mk.inj h).2]; exact lowerAd_entries_mono c _ _ _ rfl x (lowerAd_entries_mono b _ _ _ rfl x (lowerAd_entries_mono a tbl _ _ rfl x hx))
  | .inv a, tbl, tbl', out, h, x, hx => by
    simp only [lowerAd] at h; rw [← (Prod.mk.inj h).2]; exact (invTable_intern_subset rfl).1 x (lowerAd_entries_mono a tbl _ _ rfl x hx)
  | .foldSum xs, tbl, tbl', out, h, x, hx => by simp only [lowerAd] at h; rw [← (Prod.mk.inj h).2]; exact lowerList_entries_mono xs tbl _ _ rfl x hx
where
  lowerList_entries_mono : ∀ (xs : List AdExpr) (tbl tbl' : InvTable) (out : List ExpRealExpr), lowerAd.lowerList tbl xs = (out, tbl') → ∀ x ∈ tbl.entries, x ∈ tbl'.entries
    | [], tbl, tbl', out, h, x, hx => by simp only [lowerAd.lowerList, Prod.mk.injEq] at h; rw [← h.2]; exact hx
    | a :: as, tbl, tbl', out, h, x, hx => by simp only [lowerAd.lowerList] at h; rw [← (Prod.mk.inj h).2]; exact lowerList_entries_mono as _ _ _ rfl x (lowerAd_entries_mono a tbl _ _ rfl x hx)

private theorem envConsistent_mono {env : DualEnv} {expEnv : ExpEnv} {t1 t2 : InvTable} (hsub : ∀ x ∈ t1.entries, x ∈ t2.entries)
    (hc : EnvConsistent env expEnv t2) : EnvConsistent env expEnv t1 :=
  ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1, fun p aid hm => hc.2.2.2.2.2.2 p aid (hsub _ hm)⟩

private theorem lowerAd_eval_sound (env : DualEnv) (expEnv : ExpEnv) :
    ∀ (e : AdExpr) (tbl tbl' : InvTable) (out : ExpRealExpr), lowerAd tbl e = (out, tbl') → EnvConsistent env expEnv tbl' → out.eval expEnv = e.eval env
  | .const _, _, _, _, h, _ => by simp only [lowerAd, Prod.mk.injEq] at h; rw [← h.1]; rfl
  | .var id, _, _, _, h, hc => by simp only [lowerAd, Prod.mk.injEq] at h; rw [← h.1]; exact hc.1 id
  | .dvar id, _, _, _, h, hc => by simp only [lowerAd, Prod.mk.injEq] at h; rw [← h.1]; exact hc.2.1 id
  | .cotan id, _, _, _, h, hc => by simp only [lowerAd, Prod.mk.injEq] at h; rw [← h.1]; exact hc.2.2.1 id
  | .param id, _, _, _, h, hc => by simp only [lowerAd, Prod.mk.injEq] at h; rw [← h.1]; exact hc.2.2.2.1 id
  | .neg a, tbl, _, _, h, hc | .scale _ a, tbl, _, _, h, hc => by
    simp only [lowerAd, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; simp only [ExpRealExpr.eval, AdExpr.eval, lowerAd_eval_sound env expEnv a tbl _ _ rfl hc]
  | .add a b, tbl, _, _, h, hc | .sub a b, tbl, _, _, h, hc | .mul a b, tbl, _, _, h, hc => by
    simp only [lowerAd, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
    simp only [ExpRealExpr.eval, AdExpr.eval, lowerAd_eval_sound env expEnv a tbl _ _ rfl (envConsistent_mono (lowerAd_entries_mono b _ _ _ rfl) hc),
      lowerAd_eval_sound env expEnv b _ _ _ rfl hc]
  | .fma a b c, tbl, _, _, h, hc => by
    simp only [lowerAd, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
    have hc2 := envConsistent_mono (lowerAd_entries_mono c _ _ _ rfl) hc
    simp only [ExpRealExpr.eval, AdExpr.eval, lowerAd_eval_sound env expEnv a tbl _ _ rfl (envConsistent_mono (lowerAd_entries_mono b _ _ _ rfl) hc2),
      lowerAd_eval_sound env expEnv b _ _ _ rfl hc2, lowerAd_eval_sound env expEnv c _ _ _ rfl hc]
  | .inv a, tbl, _, _, h, hc => by
    simp only [lowerAd, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
    have hintern := invTable_intern_subset (tbl := (lowerAd tbl a).2) (p := ExpPoly.ofExpr (lowerAd tbl a).1)
      (aid := ((lowerAd tbl a).2.intern (ExpPoly.ofExpr (lowerAd tbl a).1)).1) (tbl' := ((lowerAd tbl a).2.intern (ExpPoly.ofExpr (lowerAd tbl a).1)).2) rfl
    simp only [ExpRealExpr.eval, AdExpr.eval]
    rw [hc.2.2.2.2.2.2 _ _ hintern.2, ExpPoly.eval_ofExpr, lowerAd_eval_sound env expEnv a tbl _ _ rfl (envConsistent_mono hintern.1 hc)]
  | .exp a, tbl, _, _, h, hc => by
    simp only [lowerAd, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
    simp only [ExpRealExpr.eval, AdExpr.eval, hc.2.2.2.2.1, lowerAd_eval_sound env expEnv a tbl _ _ rfl hc]
  | .rsqrt a, tbl, _, _, h, hc => by
    simp only [lowerAd, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
    simp only [ExpRealExpr.eval, AdExpr.eval, hc.2.2.2.2.2.1, lowerAd_eval_sound env expEnv a tbl _ _ rfl hc]
  | .foldSum xs, tbl, _, _, h, hc => by simp only [lowerAd, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; exact lowerList_eval_sound env expEnv xs tbl _ _ rfl hc
where
  lowerList_eval_sound (env : DualEnv) (expEnv : ExpEnv) :
      ∀ (xs : List AdExpr) (tbl tbl' : InvTable) (out : List ExpRealExpr), lowerAd.lowerList tbl xs = (out, tbl') → EnvConsistent env expEnv tbl' →
        ExpRealExpr.eval.evalSum expEnv out = AdExpr.eval.evalSum env xs
    | [], _, _, _, h, _ => by simp only [lowerAd.lowerList, Prod.mk.injEq] at h; rw [← h.1]; rfl
    | a :: as, tbl, _, _, h, hc => by
      simp only [lowerAd.lowerList, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      simp only [ExpRealExpr.eval.evalSum, AdExpr.eval.evalSum,
        lowerAd_eval_sound env expEnv a tbl _ _ rfl (envConsistent_mono (lowerAd_entries_mono.lowerList_entries_mono as _ _ _ rfl) hc),
        lowerList_eval_sound env expEnv as _ _ _ rfl hc]

private theorem polyPow_eval (env : ExpEnv) (d : ExpPoly) : ∀ n : Nat, (polyPow d n).eval env = (d.eval env) ^ n
  | 0 => by simp [polyPow, ExpPoly.eval_const]
  | n + 1 => by simp only [polyPow, ExpPoly.eval_mul, polyPow_eval env d n, Rat.pow_succ]; grind

private theorem evalMono_removeAtom (f : Nat → Rat) (aid : Nat) :
    ∀ xs : List Nat, evalMono f xs = (f aid) ^ (countAtom aid xs) * evalMono f (removeAtom aid xs)
  | [] => by simp [evalMono, countAtom, removeAtom]
  | x :: xs => by
    simp only [evalMono, countAtom, removeAtom]; by_cases h : (x == aid) = true
    · obtain rfl := beq_iff_eq.mp h; simp only [h, ↓reduceIte]; rw [evalMono_removeAtom f x xs, show f x ^ (1 + countAtom x xs) = f x * f x ^ countAtom x xs by rw [Nat.add_comm, Rat.pow_succ]; grind]; grind
    · simp only [h, Bool.false_eq_true, ↓reduceIte, evalMono]; rw [evalMono_removeAtom f aid xs, Nat.zero_add]; grind

private theorem pow_mul_inv_pow {r : Rat} (hr : r ≠ 0) : ∀ k : Nat, r ^ k * (r⁻¹) ^ k = 1
  | 0 => by simp
  | k + 1 => by rw [Rat.pow_succ, Rat.pow_succ]; have ih := pow_mul_inv_pow hr k; have := Rat.mul_inv_cancel r hr; grind

private theorem pow_add_rat (r : Rat) (a b : Nat) : r ^ (a + b) = r ^ a * r ^ b := by
  induction b with | zero => simp | succ _ ih => rw [← Nat.add_assoc, Rat.pow_succ, Rat.pow_succ, ih]; grind

private theorem clearAtomTerms_eval (env : ExpEnv) (aid : Nat) (d : ExpPoly) (deg : Nat) (hd : d.eval env ≠ 0) (ha : env.atomVal aid = (d.eval env)⁻¹) :
    ∀ (ts : ExpTerms), maxAtomDegTerms aid ts ≤ deg → (clearAtomTerms aid d deg ts).eval env = (d.eval env) ^ deg * ts.eval env
  | .nil, _ => by simp [clearAtomTerms, ExpPoly.eval_zero, ExpTerms.eval]
  | .cons (.mk vs ats ea e2a rs) c rest, hdeg => by
    simp only [maxAtomDegTerms] at hdeg
    have hk := Nat.le_trans (Nat.le_max_left ..) hdeg; have hrest := Nat.le_trans (Nat.le_max_right ..) hdeg
    simp only [clearAtomTerms, ExpPoly.eval_add, ExpPoly.eval_mul, polyPow_eval, clearAtomTerms_eval env aid d deg hd ha rest hrest, ExpPoly.eval, ExpTerms.eval, ExpMono.eval]
    rw [evalMono_removeAtom env.atomVal aid ats, ha]
    have hcancel : (d.eval env) ^ deg * ((d.eval env)⁻¹) ^ (countAtom aid ats) = (d.eval env) ^ (deg - countAtom aid ats) := by
      have h1 : (d.eval env) ^ deg = (d.eval env) ^ (deg - countAtom aid ats) * (d.eval env) ^ (countAtom aid ats) := by rw [← pow_add_rat, Nat.sub_add_cancel hk]
      have h2 := pow_mul_inv_pow hd (countAtom aid ats); grind
    rw [← hcancel]; grind

private theorem rat_pow_ne_zero {r : Rat} (hr : r ≠ 0) : ∀ n : Nat, r ^ n ≠ 0
  | 0 => by simp
  | n + 1 => fun h => by
    rw [Rat.pow_succ] at h; have hmul := congrArg (· * r⁻¹) h
    rw [Rat.mul_assoc, Rat.mul_inv_cancel r hr, Rat.mul_one, Rat.zero_mul] at hmul; exact rat_pow_ne_zero hr n hmul

private theorem clearAtom_zero_imp (env : ExpEnv) (aid : Nat) (d p : ExpPoly) (hd : d.eval env ≠ 0)
    (ha : env.atomVal aid = (d.eval env)⁻¹) (h0 : (clearAtom aid d p).eval env = 0) : p.eval env = 0 := by
  unfold clearAtom at h0; dsimp only at h0; split at h0; · exact h0
  · cases p with | mk ts =>
    rw [clearAtomTerms_eval env aid d (maxAtomDeg aid (.mk ts)) hd ha ts (Nat.le_refl _)] at h0
    have hinv := congrArg (((d.eval env) ^ maxAtomDeg aid (.mk ts))⁻¹ * ·) h0
    rwa [← Rat.mul_assoc, Rat.inv_mul_cancel _ (rat_pow_ne_zero hd _), Rat.one_mul, Rat.mul_zero] at hinv

private theorem clearAllInvs_zero_imp (env : ExpEnv) :
    ∀ (entries : List (ExpPoly × Nat)) (p : ExpPoly), (∀ d aid, (d, aid) ∈ entries → d.eval env ≠ 0 ∧ env.atomVal aid = (d.eval env)⁻¹) →
      (clearAllInvs entries p).eval env = 0 → p.eval env = 0
  | [], _, _, h0 => h0
  | (d, aid) :: rest, p, hvalid, h0 => by
    simp only [clearAllInvs, List.foldl_cons] at h0
    have ⟨hd, ha⟩ := hvalid d aid (List.mem_cons_self ..)
    exact clearAtom_zero_imp env aid d p hd ha (clearAllInvs_zero_imp env rest _ (fun d' aid' hm => hvalid d' aid' (List.mem_cons_of_mem _ hm)) h0)

private theorem innerExpr_eval (env : DualEnv) :
    ∀ (as bs : List AdExpr), (innerExpr as bs).eval env = innerRat (as.map (AdExpr.eval env)) (bs.map (AdExpr.eval env))
  | [], _ | _ :: _, [] => rfl | _ :: as, _ :: bs => by simp only [innerExpr, AdExpr.eval, List.map_cons, innerRat, innerExpr_eval env as bs]

theorem checkAdjointEquiv_sound {fwd bwd : List AdExpr} (hchk : checkAdjointEquiv fwd bwd = true) (env : DualEnv) (expEnv : ExpEnv)
    (hc : EnvConsistent env expEnv (lowerAd (lowerAd {} (innerExpr (cotanVec fwd.length) (fwd.map dExpr))).2 (innerExpr bwd (dvarVec bwd.length))).2)
    (hnz : AllDenomsNonzero expEnv (lowerAd (lowerAd {} (innerExpr (cotanVec fwd.length) (fwd.map dExpr))).2 (innerExpr bwd (dvarVec bwd.length))).2) :
    innerRat ((cotanVec fwd.length).map (AdExpr.eval env)) ((fwd.map dExpr).map (AdExpr.eval env)) =
    innerRat (bwd.map (AdExpr.eval env)) ((dvarVec bwd.length).map (AdExpr.eval env)) := by
  let lhsAd := innerExpr (cotanVec fwd.length) (fwd.map dExpr); let rhsAd := innerExpr bwd (dvarVec bwd.length)
  let p1 := lowerAd {} lhsAd; let p2 := lowerAd p1.2 rhsAd
  unfold checkAdjointEquiv at hchk; dsimp only at hchk
  have hlhs := lowerAd_eval_sound env expEnv lhsAd {} p1.2 p1.1 rfl (envConsistent_mono (lowerAd_entries_mono rhsAd p1.2 p2.2 p2.1 rfl) hc)
  have hrhs := lowerAd_eval_sound env expEnv rhsAd p1.2 p2.2 p2.1 rfl hc
  have hdiff0 : ((ExpPoly.ofExpr p1.1).sub (ExpPoly.ofExpr p2.1)).eval expEnv = 0 := by
    split at hchk
    · rename_i heq; rw [ExpPoly.eq_of_beq heq]; rfl
    · exact clearAllInvs_zero_imp expEnv p2.2.entries _ (fun d aid hm => ⟨hnz d aid hm, hc.2.2.2.2.2.2 d aid hm⟩) (by rw [ExpPoly.eq_of_beq hchk]; rfl)
  rw [ExpPoly.eval_sub, ExpPoly.eval_ofExpr, ExpPoly.eval_ofExpr, hlhs, hrhs] at hdiff0
  rw [← innerExpr_eval, ← innerExpr_eval]; grind

def AdjointHolds (fwd bwd : List AdExpr) (env : DualEnv) : Prop :=
  innerRat ((cotanVec fwd.length).map (AdExpr.eval env)) ((fwd.map dExpr).map (AdExpr.eval env)) =
  innerRat (bwd.map (AdExpr.eval env)) ((dvarVec bwd.length).map (AdExpr.eval env))

private theorem list_range_2 : List.range 2 = [0, 1] := rfl
private theorem list_range_3 : List.range 3 = [0, 1, 2] := rfl

theorem linear_adjoint_verified (env : DualEnv) : AdjointHolds linearFwd linearBwd env := by
  simp [AdjointHolds, linearFwd, linearBwd, cotanVec, dvarVec, list_range_3, dExpr, innerRat, AdExpr.eval]; grind
theorem quadratic_adjoint_verified (env : DualEnv) : AdjointHolds quadraticFwd quadraticBwd env := by
  simp [AdjointHolds, quadraticFwd, quadraticBwd, cotanVec, dvarVec, dExpr, innerRat, AdExpr.eval]; grind
theorem rmsnorm_adjoint_verified (env : DualEnv) : AdjointHolds rmsnormFwd rmsnormBwd env := by
  simp [AdjointHolds, rmsnormFwd, rmsnormBwd, rmsnormR, cotanVec, dvarVec, list_range_2, dExpr, innerRat, AdExpr.eval]; grind
theorem rmsnorm_buggy_refuted : ∃ env : DualEnv, ¬ AdjointHolds rmsnormFwd rmsnormBwdBuggy env := by
  refine ⟨{ x := fun _ => 1, u := fun _ => 1, v := fun _ => 1, p := fun _ => 1, expFn := fun _ => 1, rsqrtFn := fun _ => 1, exp_zero := rfl, exp_add := fun _ _ => by simp }, ?_⟩
  simp [AdjointHolds, rmsnormFwd, rmsnormBwdBuggy, rmsnormR, cotanVec, dvarVec, list_range_2, dExpr, innerRat, AdExpr.eval]; grind
theorem swiglu_adjoint_verified (env : DualEnv) (hne : 1 + env.expFn (-env.x 0) ≠ 0) : AdjointHolds swigluFwd swigluBwd env := by
  have := Rat.mul_inv_cancel _ hne
  simp [AdjointHolds, swigluFwd, swigluBwd, swigluSig, cotanVec, dvarVec, list_range_2, dExpr, innerRat, AdExpr.eval]; grind
theorem softmax_adjoint_verified (env : DualEnv) : AdjointHolds softmaxFwd softmaxBwd env := by
  simp [AdjointHolds, softmaxFwd, softmaxBwd, softmaxP0, softmaxP1, softmaxInvS, cotanVec, dvarVec, list_range_2, dExpr, innerRat, AdExpr.eval]; grind

end AIRLean.Prove.DualAd
