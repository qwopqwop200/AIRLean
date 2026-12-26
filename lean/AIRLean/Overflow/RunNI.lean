import AIRLean.Overflow.CheckDefs
import AIRLean.Overflow.Run
import AIRLean.Overflow.DemandedGuardDefs

/-!
# The taint of a thread run

`run` marks the registers that depend on loaded data (`data`: the havocs the lowering made for
loaded values, call results, unknown recorded values) and stops at a branch or `assume` on such a
register. `run_ni`: a finding `run` reports untainted is found again, with the same offsets, by
the run that gives the data havocs any other values in their ranges (and every other havoc the
same value). So a wrap `overflowcheck` calls DEFINITE does not rest on the values the model
picked for the data (`definite_sound`): with the thread ids of the witness and the recorded
launch, every value of the loaded data reaches the access with the same wrap.
-/

namespace AIRLean.Overflow

/-- `overflowcheck`'s DEFINITE for a recorded launch: the wrap is untainted, its exact offset is
inside a buffer of at most `cap` bytes, no `nsw`/`nuw` flag is on the offset's computation
(a wrap there is undefined behaviour the compiler may evaluate in 64 bits), and no DemandedBits
guard (`demandedReasons`) downgraded the wrap to undecided/SUSPECT. -/
def definiteWrap (cap size : Int) (flags : List String) (f : Finding)
    (demandedReasons : List String := []) : Bool :=
  !f.tainted && decide (0 ≤ f.ex) && decide (f.ex + size ≤ cap) && flags.isEmpty &&
    demandedReasons.isEmpty

/-- A thread-run finding annotated with any DemandedBits guard downgrade reasons evaluated at the
exact register state when `.acc` executed. -/
structure GuardedFinding where
  finding : Finding
  demandedReasons : List String := []
  deriving Repr, Inhabited

/-- Run one thread identically to `run`, additionally evaluating `demandedReasonsAt` at each
access where a wrap is recorded. -/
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
              let rs := demandedReasonsAt guards (accSlices.getD id {}) id s.regs
              found.push ⟨f, rs⟩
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
            | some s' =>
              runGuarded p pick data guards accSlices fuel s'
                (taintMoves t ((b.term[k]?.map (·.2.moves)).getD [])) found
            | none => (found, "stuck")

end AIRLean.Overflow
