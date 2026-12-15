import AIRLean.Sem.FinderSound

/-!
# A DEFINITE access through null is not an unbound buffer's (docs/findings.md)

The finder reports an access through null with `nullFnd?` and then `unboundFnd`: a null that may
be a buffer argument the launch never binds (`mayBeUnbound`) is SUSPECT, since Metal does not say
what an unbound index holds. So a DEFINITE null access faults in the replay's memory, rests on
the monitor's basis, and its address cannot be an unbound argument's: it is a `setBuffer:nil`
argument's or a constant null.
-/

namespace AIRLean.Sem.FinderUnbound
open AIRLean.IR AIRLean.Sem AIRLean.Sem.Eval AIRLean.Sem.Shadow AIRLean.Sem.Monitor AIRLean.Sem.Finder

theorem null_access_definite {c : Cfg} {fn : Nat} {o : Option Opnd} {ctx : ThreadCtx}
    {kind : String} {line : Nat} {pa : Path} {a : Sh} {q : Ptr} {n : Nat} {x : Fnd}
    (h : nullFnd? ctx kind line pa a q n = some x) (hraw : isRaw q = false) (m : Mem) (w : Bool)
    (hd : (unboundFnd c fn o x).definite = true) :
    m.access q n w = .error (.nullDeref w) ∧ (Basis.access pa a).Holds ∧
      mayBeUnbound c fn (rootsAt c fn o) = false := by
  obtain ⟨hx, hm⟩ := unboundFnd_definite hd
  obtain ⟨hf, -, -, hb⟩ := FinderSound.nullFnd_definite h hraw m w
  exact ⟨hf, hb hx, hm⟩

end AIRLean.Sem.FinderUnbound
