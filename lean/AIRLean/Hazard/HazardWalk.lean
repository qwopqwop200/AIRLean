import Lean.Data.Json

/-!
# The readers of an unwritten-read's output (`hazardcheck` `unwritten_walk`)

Walks operations after a producer launch up to the first committed writer (`walk`, `walk_sound`),
following one blit-copy hop (`via?`, `reads`).
-/

namespace AIRLean.HazardWalk
open Lean

structure WOp where
  cb : Nat
  unc : Bool
  line : Bool
  copy : Bool
  binds : List (Nat × Bool × Bool)
  reads : List (Nat × Nat × Nat)
  writes : List (Nat × Nat)

def bind? (o : WOp) (u : Nat) : Option (Bool × Bool) := (o.binds.find? (·.1 == u)).map (·.2)

def stops (u : Nat) (o : WOp) : Bool :=
  match bind? o u with | some (na, mw) => !o.unc && !na && mw | none => false

def here (u : Nat) (c : Bool) (o : WOp) : Bool :=
  match bind? o u with
  | some (na, _) => !o.unc && !na && (o.line || (c && o.copy && o.reads.any (·.1 == u)))
  | none => false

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
      · obtain rfl := List.mem_singleton.mp h
        exact ⟨[], o, rest, rfl, by simp⟩
      · simp at h
    · split at h
      · simp at h
      · rename_i hs
        obtain ⟨pre, o', post, hl, hp⟩ := ih h
        refine ⟨(k, o) :: pre, o', post, by simp [hl], fun p hp' => ?_⟩
        rcases List.mem_cons.mp hp' with rfl | hp'
        · simpa using hs
        · exact hp p hp'

def after (ops : Array WOp) (i : Nat) : List (Nat × WOp) :=
  (List.range' (i + 1) (ops.size - (i + 1))).filterMap fun j => ops[j]?.map (j, ·)

def filled (ops : Array WOp) (i u : Nat) : Bool :=
  (ops[i]?.map fun p => (List.range i).any fun j =>
    (ops[j]?.map fun o => o.cb == p.cb && (bind? o u |>.map (·.2)).getD false).getD false).getD false

def via? (o : WOp) (j u : Nat) : Option (Nat × Nat × Nat × Nat × Nat) := do
  let (_, lo, hi) ← o.reads.find? (·.1 == u)
  match o.writes.filter (·.1 != u) with
  | [(d, off)] => some (j, d, lo, hi, off)
  | _ => none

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

def answerRow (r : Json) : Except String Json := do
  let ops ← (← r.getObjValAs? (Array Json) "ops").mapM opOf
  let out ← (← r.getObjValAs? (Array Json) "q").mapM fun q => do
    let i ← natAt q 0; let u ← natAt q 1
    let rs := (reads ops i u).map fun (j, v) =>
      Json.arr #[toJson j, match v with
        | some (c, d, lo, hi, off) => toJson [c, d, lo, hi, off]
        | none => Json.null]
    return Json.mkObj [("filled", filled ops i u), ("reads", Json.arr rs.toArray)]
  return Json.arr out

def answers (j : Json) : List (String × Json) :=
  match j.getObjValD "unwritten_walk" with
  | .arr rs => [("unwritten_walk", Json.arr (rs.map fun r =>
      match answerRow r with | .ok a => a | .error e => Json.str s!"!{e}"))]
  | _ => []

end AIRLean.HazardWalk
