import Lean.Data.Json

/-!
# The readers of an unwritten-read's output (`hazardcheck` `unwritten_walk`)

Which later operations read the output of an MLX custom kernel launch, up to the first one that
may write it: the stop guards the unwritten-read rule against a
reader that sees bytes another operation wrote, so it is decided here. `Cmd.HazardCheck` /
`Cmd.HazardExtCmd` supplies a process image's operations in order with the uids each binds
(`HazardBindRead` adds the facts of each binding, may write and cannot access:
`HazardBind.opMayWrite`, `HazardBind.noAccess`), the blit copies' ranges, and the
(producer, buffer) pairs it asks about; Lean answers for each whether an earlier operation of
the producer's command buffer may write the buffer (`filled`), and the readers (`reads`): the
dispatches after it that bind the buffer, and those of the destination of a blit copy of it
(followed one step), each walk stopping at the first committed operation that may write
(`walk_sound`: no operation before a reader stops the walk).
-/

namespace AIRLean.HazardWalk
open Lean

/-- One operation of the process image: its command buffer, whether it was never committed, a
dispatch with a dispatch line (`line`) or a blit copy (`copy`), its bindings (uid, cannot
access, may write), and a copy's source ranges (uid, lo, hi) and destination offsets (uid, lo). -/
structure WOp where
  cb : Nat
  unc : Bool
  line : Bool
  copy : Bool
  binds : List (Nat × Bool × Bool)
  reads : List (Nat × Nat × Nat)
  writes : List (Nat × Nat)

/-- The binding of buffer `u`: (cannot access, may write). -/
def bind? (o : WOp) (u : Nat) : Option (Bool × Bool) :=
  (o.binds.find? (·.1 == u)).map (·.2)

/-- `o` ends the walk over buffer `u`: a committed operation that can access it and may write it. -/
def stops (u : Nat) (o : WOp) : Bool :=
  match bind? o u with
  | some (na, mw) => !o.unc && !na && mw
  | none => false

/-- `o` is a reader of `u` (with `c`, a blit copy that reads it too). -/
def here (u : Nat) (c : Bool) (o : WOp) : Bool :=
  match bind? o u with
  | some (na, _) => !o.unc && !na && (o.line || (c && o.copy && o.reads.any (·.1 == u)))
  | none => false

/-- The readers of `u` among `l` (positions, operations in order), up to and including the first
operation that stops the walk. -/
def walk (u : Nat) (c : Bool) : List (Nat × WOp) → List Nat
  | [] => []
  | (j, o) :: rest => (if here u c o then [j] else []) ++ (if stops u o then [] else walk u c rest)

/-- A reader comes after no operation that stops the walk. -/
theorem walk_sound {u : Nat} {c : Bool} {l : List (Nat × WOp)} {j : Nat} (h : j ∈ walk u c l) :
    ∃ pre o post, l = pre ++ (j, o) :: post ∧ ∀ p ∈ pre, stops u p.2 = false := by
  induction l with
  | nil => simp [walk] at h
  | cons x rest ih =>
    obtain ⟨k, o⟩ := x
    simp only [walk, List.mem_append] at h
    rcases h with h | h
    · split at h
      · simp only [List.mem_singleton] at h
        subst h
        exact ⟨[], o, rest, rfl, by simp⟩
      · simp at h
    · split at h
      · simp at h
      · rename_i hs
        obtain ⟨pre, o', post, hl, hp⟩ := ih h
        refine ⟨(k, o) :: pre, o', post, by simp [hl], ?_⟩
        intro p hp'
        simp only [List.mem_cons] at hp'
        rcases hp' with rfl | hp'
        · simpa using hs
        · exact hp p hp'

/-- The operations after position `i`, with their positions. -/
def after (ops : Array WOp) (i : Nat) : List (Nat × WOp) :=
  (List.range' (i + 1) (ops.size - (i + 1))).filterMap fun j => ops[j]?.map (j, ·)

/-- An operation of `ops[i]`'s command buffer before it may write `u`. -/
def filled (ops : Array WOp) (i u : Nat) : Bool :=
  match ops[i]? with
  | some p => (List.range i).any fun j => match ops[j]? with
      | some o => o.cb == p.cb && match bind? o u with
          | some (_, mw) => mw
          | none => false
      | none => false
  | none => false

/-- A blit copy at `j` of `u` read through: (copy position, destination uid, source lo, hi,
destination offset); none for a copy within the buffer. -/
def via? (o : WOp) (j u : Nat) : Option (Nat × Nat × Nat × Nat × Nat) := do
  let (_, lo, hi) ← o.reads.find? (·.1 == u)
  match o.writes.filter (·.1 != u) with
  | [(d, off)] => some (j, d, lo, hi, off)
  | _ => none

/-- The readers of `u` after `ops[i]`: (reader position, the copy it reads through). -/
def reads (ops : Array WOp) (i u : Nat) : List (Nat × Option (Nat × Nat × Nat × Nat × Nat)) :=
  (walk u true (after ops i)).flatMap fun j =>
    match ops[j]? with
    | some o =>
      if o.line then [(j, none)]
      else match via? o j u with
        | some v@(_, d, _, _, _) => (walk d false (after ops j)).map (·, some v)
        | none => []
    | none => []

/-! ## The question -/

def natAt (r : Json) (i : Nat) : Except String Nat := do (← r.getArrVal? i).getNat?
def boolAt (r : Json) (i : Nat) : Except String Bool := do (← r.getArrVal? i).getBool?
def arrAt (r : Json) (i : Nat) : Except String (Array Json) := do (← r.getArrVal? i).getArr?

def opOf (r : Json) : Except String WOp := do
  let kind ← (← r.getArrVal? 2).getStr?
  let binds ← (← arrAt r 3).toList.mapM fun b => do pure (← natAt b 0, ← boolAt b 1, ← boolAt b 2)
  let reads ← (← arrAt r 4).toList.mapM fun b => do pure (← natAt b 0, ← natAt b 1, ← natAt b 2)
  let writes ← (← arrAt r 5).toList.mapM fun b => do pure (← natAt b 0, ← natAt b 1)
  return { cb := ← natAt r 0, unc := ← boolAt r 1, line := kind == "line", copy := kind == "copy",
           binds, reads, writes }

/-- The answer to an `unwritten_walk` row `{ops, q}`: per `[i, u]` of `q`, `{filled, reads}`. -/
def answerRow (r : Json) : Except String Json := do
  let ops ← ((← r.getObjValAs? (Array Json) "ops").mapM opOf)
  let qs ← r.getObjValAs? (Array Json) "q"
  let out ← qs.mapM fun q => do
    let i ← natAt q 0
    let u ← natAt q 1
    let rs := (reads ops i u).map fun (j, v) =>
      Json.arr #[toJson j, match v with
        | some (c, d, lo, hi, off) => toJson [c, d, lo, hi, off]
        | none => Json.null]
    return Json.mkObj [("filled", filled ops i u), ("reads", Json.arr rs.toArray)]
  return Json.arr out

def answers (j : Json) : List (String × Json) :=
  match j.getObjValD "unwritten_walk" with
  | .arr rs => [("unwritten_walk", Json.arr (rs.map fun r =>
      match answerRow r with
      | .ok a => a
      | .error e => Json.str s!"!{e}"))]
  | _ => []

end AIRLean.HazardWalk
