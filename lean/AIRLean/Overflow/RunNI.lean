import AIRLean.Overflow.CheckDefs
import AIRLean.Overflow.Run
import AIRLean.Overflow.DemandedGuardDefs

/-!
# The taint of a thread run (`Overflow/RunNI`)
-/

namespace AIRLean.Overflow

/-- `overflowcheck`'s DEFINITE predicate for a recorded launch. -/
def definiteWrap (cap size : Int) (flags : List String) (f : Finding)
    (demandedReasons : List String := []) : Bool :=
  !f.tainted && decide (0 ≤ f.ex) && decide (f.ex + size ≤ cap) && flags.isEmpty &&
    demandedReasons.isEmpty

structure GuardedFinding where
  finding : Finding
  demandedReasons : List String := []
  deriving Repr, Inhabited

/-- Run one thread identically to `run`, evaluating `demandedReasonsAt` on wraps. -/
def runGuarded (p : Prog) (pick : Nat → Int) (data : Nat → Bool)
    (guards : Array DemandedSite) (accSlices : Std.HashMap Nat (Std.HashSet Nat)) :
    Nat → St → Array Bool → Array GuardedFinding → Array GuardedFinding × String
  | 0, _, _, found => (found, "fuel")
  | fuel + 1, s, t, found =>
    match p.blocks[s.blk]? with
    | none => (found, "stuck")
    | some b =>
      match b.ins[s.pc]? with
      | some i =>
        if taintedAssume t i then (found, "tainted assume") else
        let found := match i with
          | .acc id a =>
            if canonS 64 (a.ir s.regs) ≠ a.ex s.regs then
              let f : Finding := ⟨id, canonS 64 (a.ir s.regs), a.ex s.regs, a.taint t⟩
              found.push ⟨f, demandedReasonsAt guards (accSlices.getD id {}) id s.regs⟩
            else found
          | _ => found
        match p.step s (havocOf pick i) 0 with
        | some s' => runGuarded p pick data guards accSlices fuel s' (taintIns data s.regs t i) found
        | none => (found, "stuck")
      | none =>
        match firstEdge s.regs b.term 0 with
        | none => (found, "ret")
        | some k =>
          if (b.term.take (k + 1)).any (fun ce => ce.1.taint t) then (found, "tainted branch")
          else match p.step s 0 k with
            | some s' => runGuarded p pick data guards accSlices fuel s'
                (taintMoves t ((b.term[k]?.map (·.2.moves)).getD [])) found
            | none => (found, "stuck")

end AIRLean.Overflow
