import AIRLean.Sem.Finder
import AIRLean.Verdict.Diffexec
import AIRLean.Verdict.RuleIds

/-!
# Computed rule ids are in `AIRLean.Verdict.ruleIdList`
-/

namespace AIRLean.Sem.RuleIdsCited
open AIRLean.Verdict

theorem badRule_cited (k : Shadow.Kind) : Finder.badRule k ∈ ruleIdList := by cases k <;> decide

theorem raceRule_cited (i : RaceDet.Info) : i.rule = "" ∨ i.rule ∈ ruleIdList := by
  unfold RaceDet.Info.rule; repeat' split
  all_goals first | exact .inl rfl | exact .inr (by decide)

theorem decide_rule_cited {approx : Bool} {k : Option Fmt} {caps : List String} {full : Bool}
    {elems : List Elem} {mis : Bool} {r : String}
    (h : (Verdict.decide approx k caps full elems mis).2 = some r) : r ∈ ruleIdList := by
  unfold Verdict.decide at h; repeat' split at h
  all_goals first | (cases h; decide) | cases h

end AIRLean.Sem.RuleIdsCited
