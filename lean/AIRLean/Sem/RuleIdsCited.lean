import AIRLean.Sem.Finder
import AIRLean.Verdict.Diffexec
import AIRLean.Verdict.RuleIds

/-!
# The rule ids the finder and stage D compute are in the table

The Lean finder and stage D name most rule ids as literals (`rule := "..."`), which
`tests/sem/test_finding_rules.py` checks against `AIRLean.Verdict.ruleIds`; the ids they compute
are checked here: the use of a bad value (`Finder.badRule`), a race (`RaceDet.Info.rule`, empty
for a benign write-write pair, which is no finding) and stage D's decision (`Verdict.decide`).
-/

namespace AIRLean.Sem.RuleIdsCited
open AIRLean.Verdict

theorem badRule_cited (k : Shadow.Kind) : Finder.badRule k ∈ ruleIdList := by
  cases k <;> decide

theorem raceRule_cited (i : RaceDet.Info) : i.rule = "" ∨ i.rule ∈ ruleIdList := by
  unfold RaceDet.Info.rule
  repeat' split
  all_goals first | exact Or.inl rfl | exact Or.inr (by decide)

theorem decide_rule_cited {approx : Bool} {k : Option Fmt} {caps : List String} {full : Bool}
    {elems : List Elem} {mis : Bool} {r : String}
    (h : (Verdict.decide approx k caps full elems mis).2 = some r) : r ∈ ruleIdList := by
  unfold Verdict.decide at h
  split at h
  · cases h; decide
  · split at h
    · cases h; decide
    · split at h
      · cases h; decide
      · cases h

end AIRLean.Sem.RuleIdsCited
