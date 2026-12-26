import AIRLean.IR.Syntax
import AIRLean.Prove.FpCert
import AIRLean.Prove.RoundoffExt
import AIRLean.Prove.FpExtractDefs

namespace AIRLean.Prove.FpExtract
open AIRLean.IR AIRLean.Prove AIRLean.Prove.FpCert

theorem extractFpExpr_deterministic (fn : IR.Function) (target : String) (targetFk : FKind)
    (summaries : List ReductionSummary) (fuel : Nat) {e1 e2 : FpExprExt}
    (h1 : extractFpExpr fn target targetFk summaries fuel = .ok e1)
    (h2 : extractFpExpr fn target targetFk summaries fuel = .ok e2) : e1 = e2 :=
  Except.ok.inj (h1 ▸ h2)

theorem extractFpExpr_rejects_unsummarized_cycle {fn : IR.Function} {target : String} {targetFk : FKind} {fuel : Nat}
    (hcyc : isCfgAcyclic fn fuel = false) : ∃ msg, extractFpExpr fn target targetFk [] fuel = .error msg :=
  ⟨"FpExtract: cyclic CFG without reduction summary", by simp [extractFpExpr, extractFpDag, hcyc, bind, Except.bind]⟩

def MixedCastStep (src dst : FKind) (ftz : Bool) (x out : Rat) : Prop :=
  if fpWidens src dst then out = x else AppleRoundStep dst ftz x out

theorem fpext_widening_exact {e : DyEst} {src dst : FKind} {ftz : Bool} {impl out exact : Rat}
    (hw : fpWidens src dst = true) (he : e.Holds impl exact) (hstep : MixedCastStep src dst ftz impl out) :
    evalCastEst? e src dst ftz = some e ∧ out = impl ∧ e.Holds out exact := by
  simp only [MixedCastStep, hw, ↓reduceIte] at hstep; subst hstep; simp [evalCastEst?, hw, he]

theorem reduceSum_bound_sound {es es' : List DyEst} {fk : FKind} {ftz : Bool} {t : DyEst.SumTree}
    (hperm : es'.Perm es) (hleaves : DyEst.ListRel (fun e p => e.Holds p.1 p.2) es' t.leaves)
    (hrnd : t.Rounded (Dy.unitRoundoff fk).toRat (Dy.appleRoundEta fk ftz).toRat) :
    reduceSumBound es' fk ftz = reduceSumBound es fk ftz ∧ (reduceSumBound es fk ftz).Holds t.val t.exactSum :=
  ⟨DyEst.permInvariantSum_perm _ _ hperm,
   DyEst.permInvariantSum_sound (Dy.unitRoundoff_nonneg fk) (Dy.appleRoundEta_nonneg fk ftz) hperm hleaves hrnd⟩

mutual
  inductive EvalExactExt : FpExprExt → (String → Rat) → Rat → Prop where
    | var {name : String} {fk : FKind} {env : String → Rat} : EvalExactExt (.var name fk) env (env name)
    | const {c : Dy} {fk : FKind} {env : String → Rat} : EvalExactExt (.const c fk) env c.toRat
    | neg {fk : FKind} {a : FpExprExt} {env : String → Rat} {v : Rat} : EvalExactExt a env v → EvalExactExt (.neg fk a) env (-v)
    | fpext {s d : FKind} {a : FpExprExt} {env : String → Rat} {v : Rat} : EvalExactExt a env v → EvalExactExt (.fpext s d a) env v
    | fptrunc {s d : FKind} {a : FpExprExt} {env : String → Rat} {v : Rat} : EvalExactExt a env v → EvalExactExt (.fptrunc s d a) env v
    | add {fk : FKind} {a b : FpExprExt} {env : String → Rat} {va vb : Rat} : EvalExactExt a env va → EvalExactExt b env vb → EvalExactExt (.add fk a b) env (va + vb)
    | sub {fk : FKind} {a b : FpExprExt} {env : String → Rat} {va vb : Rat} : EvalExactExt a env va → EvalExactExt b env vb → EvalExactExt (.sub fk a b) env (va - vb)
    | mul {fk : FKind} {a b : FpExprExt} {env : String → Rat} {va vb : Rat} : EvalExactExt a env va → EvalExactExt b env vb → EvalExactExt (.mul fk a b) env (va * vb)
    | div {fk : FKind} {a b : FpExprExt} {env : String → Rat} {va vb : Rat} : EvalExactExt a env va → EvalExactExt b env vb → vb ≠ 0 → EvalExactExt (.div fk a b) env (va / vb)
    | fma {fk : FKind} {a b c : FpExprExt} {env : String → Rat} {va vb vc : Rat} : EvalExactExt a env va → EvalExactExt b env vb → EvalExactExt c env vc → EvalExactExt (.fma fk a b c) env (va * vb + vc)
    | sqrt {fk : FKind} {a : FpExprExt} {env : String → Rat} {va r : Rat} : EvalExactExt a env va → 0 ≤ r → r * r = va → EvalExactExt (.sqrt fk a) env r
    | reduceSum {fk : FKind} {terms : List FpExprExt} {env : String → Rat} {vs : List Rat} : EvalExactExtList terms env vs → EvalExactExt (.reduceSum fk terms) env (vs.foldr (· + ·) 0)
    | loopAccum {fk : FKind} {init : FpExprExt} {terms : List FpExprExt} {env : String → Rat} {v0 : Rat} {vs : List Rat} :
        EvalExactExt init env v0 → EvalExactExtList terms env vs → EvalExactExt (.loopAccum fk init terms) env (v0 + vs.foldr (· + ·) 0)

  inductive EvalExactExtList : List FpExprExt → (String → Rat) → List Rat → Prop where
    | nil {env : String → Rat} : EvalExactExtList [] env []
    | cons {e : FpExprExt} {es : List FpExprExt} {env : String → Rat} {v : Rat} {vs : List Rat} :
        EvalExactExt e env v → EvalExactExtList es env vs → EvalExactExtList (e :: es) env (v :: vs)
end

end AIRLean.Prove.FpExtract
