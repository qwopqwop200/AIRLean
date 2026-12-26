import AIRLean.Sem.MonitorCore
import AIRLean.Sem.Rules

namespace AIRLean.Sem.Monitor
open AIRLean.Sem.Shadow AIRLean.Sem.Rules

theorem markNew1_isExact (line : Nat) (x : Sh) (v : Val) : (markNew1 line x v).isExact = x.isExact := by
  unfold markNew1; split <;> rfl

theorem foldl_join_isExact (l : List Sh) (init : Sh) (h : (l.foldl Sh.join init).isExact = true) :
    init.isExact = true ∧ ∀ a ∈ l, a.isExact = true := by
  induction l generalizing init with
  | nil => simpa using h
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := ih _ h; obtain ⟨h3, h4⟩ := Sh.join_isExact h1
    exact ⟨h3, by simp only [List.mem_cons, forall_eq_or_imp]; exact ⟨h4, h2⟩⟩

theorem scalarSh_exact {line : Nat} {args : Array Sh} {res : Val} {ap : Bool}
    (h : (scalarSh line args res ap).isExact = true) :
    ap = false ∧ ∀ a ∈ args.toList, a.isExact = true := by
  unfold scalarSh at h; rw [markNew1_isExact] at h
  cases ap
  · simp only [Bool.false_eq_true, ite_false] at h; rw [← Array.foldl_toList] at h
    exact ⟨rfl, (foldl_join_isExact _ _ h).2⟩
  · simp [Sh.approx_not_exact] at h

theorem scalarSh_refines_join {V B K F : Type} (S : TaintNIFull.Sem V B K F) (cls : K → Lvl)
    (k : K) (vs : List V) {line : Nat} {args : Array Sh} {res : Val} {ap : Bool}
    (hdet : det (S.sem k vs) = false → ap = true)
    (h : (scalarSh line args res ap).isExact = true) :
    (joinMon S cls).rsh k (args.toList.map (·.lvl)) vs = .exact := by
  obtain ⟨hap, hall⟩ := scalarSh_exact h
  have hd : det (S.sem k vs) = true := by cases hc : det (S.sem k vs) <;> simp_all [hap]
  simp only [joinMon, hd, ite_true, lvlAll_exact, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  intro a ha; simpa [Sh.isExact] using hall a ha

theorem writeSh_high {p : Path} (h : p.high = true) (x : Sh) :
    writeSh p (.one x) = .one x.raise := by simp [writeSh, h]

theorem lvlCode_join (a b : Lvl) : lvlCode (a.join b) = lvlCode a ||| lvlCode b := by
  cases a <;> cases b <;> decide

theorem codeLvl_lvlCode (a : Lvl) : codeLvl (lvlCode a) = a := by
  cases a <;> decide

end AIRLean.Sem.Monitor
