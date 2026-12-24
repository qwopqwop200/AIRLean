import AIRLean.Sem.MonitorCore
import AIRLean.Sem.Rules

namespace AIRLean.Sem.Monitor
open AIRLean.Sem.Shadow AIRLean.Sem.Rules

/-- The monitor refines the proof's level monitor `Rules.joinMon` on scalar operations: when its
result is exact, so is `joinMon`'s (`TaintNIFull.Mon.rsh`), for any semantics, provided the
operations the semantics leaves undetermined (approximate ones, freeze of undef) are the ones the
evaluator marks approximate. -/
theorem scalarSh_refines_join {V B K F : Type} (S : TaintNIFull.Sem V B K F) (cls : K → Lvl)
    (k : K) (vs : List V) {line : Nat} {args : Array Sh} {res : Val} {ap : Bool}
    (hdet : det (S.sem k vs) = false → ap = true)
    (h : (scalarSh line args res ap).isExact = true) :
    (joinMon S cls).rsh k (args.toList.map (·.lvl)) vs = .exact := by
  obtain ⟨hap, hall⟩ := scalarSh_exact h
  have hd : det (S.sem k vs) = true := by
    cases hc : det (S.sem k vs)
    · exact absurd (hdet hc) (by simp [hap])
    · rfl
  simp only [joinMon, hd, ite_true]
  apply lvlAll_exact.2
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
  simpa [Sh.isExact] using hall a ha

end AIRLean.Sem.Monitor
