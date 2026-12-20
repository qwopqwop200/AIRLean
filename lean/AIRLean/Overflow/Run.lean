import AIRLean.Overflow.Model

/-!
# Running one thread of the overflow model

`run` executes the model deterministically: each `havoc` takes the value `pick` gives its
register, each terminator the first edge whose condition holds. At every access where the
64-bit offset the IR uses differs from the exact offset it records a finding. `run_sound`: every
finding is a reachable state of the model at that access with those two offsets, so the wrap
it reports happens in an execution of the model (with the havoc ranges the program was lowered
with: the realism assumptions, or the recorded sizes of a launch).

`run` also keeps a taint bit per register (values that depend on loaded data or on a poison
result) and stops at a branch or an `assume` on tainted data. `run_sound` does not need it;
`Overflow/RunNI.lean` proves what it gives: an untainted finding is found again for every other
value of the data (`run_ni`).
-/

namespace AIRLean.Overflow

structure Finding where
  id : Nat
  /-- The 64-bit offset the IR uses. -/
  ir : Int
  /-- The exact offset. -/
  ex : Int
  tainted : Bool
  deriving Repr, Inhabited

def Opnd.taint (t : Array Bool) : Opnd → Bool
  | .r i => t.getD i false
  | .k _ => false

def Cond.taint (t : Array Bool) : Cond → Bool
  | .cmp _ _ a b => a.taint t || b.taint t
  | .and c d | .or c d => c.taint t || d.taint t
  | .not c => c.taint t
  | .lit _ => false
  | .rng a _ _ => a.taint t

def AOp.poison (op : AOp) (w : Nat) (x y : Int) : Bool :=
  match op with
  | .udiv | .urem => canonU w y == 0
  | .sdiv | .srem =>
    canonS w y == 0 || (w > 0 && canonS w x == -pw (w - 1) && canonS w y == -1)
  | .lshr | .ashr | .shl => decide (w ≤ canonU w y)
  | _ => false

/-- Taint after instruction `i` (`data d`: register `d`'s havoc is loaded data). -/
def taintIns (data : Nat → Bool) (s : Regs) (t : Array Bool) : Ins → Array Bool
  | .ring _ d a b => t.setIfInBounds d (a.taint t || b.taint t)
  | .sext d _ a | .zext d _ a | .copy d a => t.setIfInBounds d (a.taint t)
  | .anch op d w a b =>
    t.setIfInBounds d (a.taint t || b.taint t || op.poison w (a.ir s) (b.ir s))
  | .setc d c => t.setIfInBounds d (c.taint t)
  | .select d c a b => t.setIfInBounds d (c.taint t || a.taint t || b.taint t)
  | .havoc d _ _ => t.setIfInBounds d (data d)
  | _ => t

def taintMoves (t : Array Bool) (ms : List (Nat × Opnd)) : Array Bool :=
  ms.foldl (fun acc m => acc.setIfInBounds m.1 (m.2.taint t)) t

def firstEdge (s : Regs) : List (Cond × Edge) → Nat → Option Nat
  | [], _ => none
  | (c, _) :: es, k => if c.eval s then some k else firstEdge s es (k + 1)

def havocOf (pick : Nat → Int) : Ins → Int
  | .havoc d _ _ => pick d
  | _ => 0

/-- An `assume` on tainted data. -/
def taintedAssume (t : Array Bool) : Ins → Bool
  | .assume c => c.taint t
  | _ => false

/-- Why a run ended: `ret`, `fuel`, `stuck` (a havoc outside its range or a false assume),
`tainted branch`, `tainted assume`. -/
def run (p : Prog) (pick : Nat → Int) (data : Nat → Bool) :
    Nat → St → Array Bool → Array Finding → Array Finding × String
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
              found.push ⟨id, canonS 64 (a.ir s.regs), a.ex s.regs, a.taint t⟩
            else found
          | _ => found
        match p.step s (havocOf pick i) 0 with
        | some s' => run p pick data fuel s' (taintIns data s.regs t i) found
        | none => (found, "stuck")
      | none =>
        match firstEdge s.regs b.term 0 with
        | none => (found, "ret")
        | some k =>
          if (b.term.take (k + 1)).any (fun ce => ce.1.taint t) then (found, "tainted branch")
          else match p.step s 0 k with
            | some s' => run p pick data fuel s' (taintMoves t ((b.term[k]?.map (·.2.moves)).getD [])) found
            | none => (found, "stuck")

/-- A finding is a reachable state at an access whose IR offset is not the exact one. -/
def Found (p : Prog) (f : Finding) : Prop :=
  ∃ s a, Reach p s ∧ (p.insOf s.blk)[s.pc]? = some (.acc f.id a) ∧
    f.ir = canonS 64 (a.ir s.regs) ∧ f.ex = a.ex s.regs ∧ f.ir ≠ f.ex

theorem run_sound (p : Prog) (pick : Nat → Int) (data : Nat → Bool) :
    ∀ (fuel : Nat) (s : St) (t : Array Bool) (found : Array Finding), Reach p s →
      (∀ f ∈ found, Found p f) → ∀ f ∈ (run p pick data fuel s t found).1, Found p f := by
  intro fuel
  induction fuel with
  | zero => intro s t found _ hf; simpa [run] using hf
  | succ fuel ih =>
    intro s t found hr hf
    simp only [run]
    split
    · simpa using hf
    · next b hb =>
      split
      · next i hi =>
        split
        · simpa using hf
        have hf' : ∀ f ∈ (match i with
            | .acc id a =>
              if canonS 64 (a.ir s.regs) ≠ a.ex s.regs then
                found.push ⟨id, canonS 64 (a.ir s.regs), a.ex s.regs, a.taint t⟩
              else found
            | _ => found), Found p f := by
          cases i with
          | acc id a =>
            simp only
            split
            · next hne =>
              intro f hm
              rcases Array.mem_push.mp hm with hm | hm
              · exact hf f hm
              · subst hm
                have hins : p.insOf s.blk = b.ins := by simp [Prog.insOf, hb]
                exact ⟨s, a, hr, by rw [hins]; exact hi, rfl, rfl, hne⟩
            · exact hf
          | _ => exact hf
        split
        · next s' hs => exact ih _ _ _ (Reach.step hr hs) hf'
        · simpa using hf'
      · split
        · simpa using hf
        · split
          · simpa using hf
          · split
            · next s' hs => exact ih _ _ _ (Reach.step hr hs) hf
            · simpa using hf

end AIRLean.Overflow
