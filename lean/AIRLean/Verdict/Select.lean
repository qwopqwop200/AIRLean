import Std.Data.HashMap
import AIRLean.JsonUtil
import AIRLean.Verdict.Guards

/-! # Candidates and selection (`Cmd.VerdictCheck` / `AIRLean.Native.Pipeline`) -/

namespace AIRLean.Verdict.Select
open Lean AIRLean.JsonUtil AIRLean.Verdict

/-! ## The grid-loss launch check -/

structure Loss where
  axis : Nat
  threads : Int
  ran : Int
  groups : Int

def lossesFrom (k : Nat) : List (Int × Int) → List Loss
  | [] => []
  | (n, t) :: r =>
    let ran := ceilDiv (n % gridAxisWrap) (max 1 t)
    let groups := ceilDiv n (max 1 t)
    (if n ≥ gridAxisWrap ∧ ran < groups then [⟨k, n, ran, groups⟩] else []) ++ lossesFrom (k + 1) r

def gridLossAxes (grid tpt : List Int) (threads : Bool) : List Loss :=
  if !(grid.all (· > 0) && tpt.all (· > 0)) then []
  else
    let tpg := if threads then grid else List.zipWith (· * ·) grid tpt
    lossesFrom 0 ((tpg.take 3).zip ((tpt ++ [1, 1, 1]).take 3))

theorem lossesFrom_mem {k : Nat} {l : List (Int × Int)} {x : Loss} (h : x ∈ lossesFrom k l) :
    (x.ran, x.groups) ∈ l.filterMap (fun (n, t) =>
      if n ≥ gridAxisWrap then some (ceilDiv (n % gridAxisWrap) (max 1 t), ceilDiv n (max 1 t)) else none) ∧
      x.ran < x.groups := by
  induction l generalizing k with
  | nil => simp [lossesFrom] at h
  | cons p r ih =>
    rcases p with ⟨n, t⟩
    simp only [lossesFrom, List.mem_append, List.filterMap_cons] at h ⊢
    rcases h with h | h
    · split at h <;> simp_all
    · obtain ⟨h1, h2⟩ := ih h; split <;> simp_all

theorem gridLossAxes_pass {g t : List Int} {th : Bool} {x : Loss} (h : x ∈ gridLossAxes g t th) :
    (x.ran, x.groups) ∈ gridLosses g t th ∧ x.ran < x.groups := by
  unfold gridLossAxes at h; unfold gridLosses; split at h
  · cases h
  · rename_i hc; simp only [hc, ite_false]; exact lossesFrom_mem h

/-! ## Merges -/

private def cmpJsonKindIx : Json → Nat
  | .null => 0 | .bool _ => 1 | .num _ => 2 | .str _ => 3 | .arr _ => 4 | .obj _ => 5

private def cmpJsonList (cmp : Json → Json → Ordering) : List Json → List Json → Ordering
  | [], [] => .eq | [], _ => .lt | _, [] => .gt
  | x :: xs, y :: ys => match cmp x y with | .eq => cmpJsonList cmp xs ys | o => o

private def cmpJsonAux : Nat → Json → Json → Ordering
  | 0, _, _ => .eq
  | _ + 1, .null, .null => .eq
  | _ + 1, .bool a, .bool b => compare a b
  | _ + 1, .num a, .num b => cmpJsonNumber a b
  | _ + 1, .str a, .str b => compare a b
  | fuel + 1, .arr a, .arr b => cmpJsonList (cmpJsonAux fuel) a.toList b.toList
  | _ + 1, a, b => compare (cmpJsonKindIx a) (cmpJsonKindIx b)

def cmpJson (a b : Json) : Ordering := cmpJsonAux 10000 a b

structure Item where
  ix : Nat
  key : String
  rank : Nat
  ord : Json

def before (a b : Item) : Bool := a.rank < b.rank || (a.rank == b.rank && cmpJson a.ord b.ord == .lt)

theorem before_rank {a b : Item} (h : before a b = true) : a.rank ≤ b.rank := by
  unfold before at h; simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at h; omega

abbrev Best := Std.HashMap String (Nat × Item)

def mergeStep (m : Best) (x : Item) : Best :=
  match m[x.key]? with
  | some (first, y) => if before x y then m.insert x.key (first, x) else m
  | none => m.insert x.key (x.ix, x)

def best (xs : List Item) : Best := xs.foldl mergeStep {}

def mergeItems (xs : List Item) : List Item :=
  ((best xs).toList.map (·.2)).mergeSort (fun a b => a.1 ≤ b.1) |>.map (·.2)

def merge (xs : List Item) : List Nat := (mergeItems xs).map (·.ix)

def Inv (done : List Item) (m : Best) : Prop :=
  (∀ x ∈ done, ∃ p : Nat × Item, m[x.key]? = some p ∧ p.2.rank ≤ x.rank) ∧
  (∀ k (p : Nat × Item), m[k]? = some p → p.2 ∈ done ∧ p.2.key = k)

theorem not_before_rank {a b : Item} (h : ¬before a b = true) : b.rank ≤ a.rank := by
  have : ¬a.rank < b.rank := fun hl => h (by simp [before, hl]); omega

private theorem inv_insert_stronger {done : List Item} {m : Best} {x : Item} {pos : Nat}
    (h : Inv done m) (hle : ∀ p, m[x.key]? = some p → x.rank ≤ p.2.rank) :
    Inv (done ++ [x]) (m.insert x.key (pos, x)) := by
  refine ⟨fun z hz => ?_, fun k p hp => ?_⟩
  · rw [Std.HashMap.getElem?_insert]
    rcases List.mem_append.mp hz with hz | hz
    · obtain ⟨p, hp, hr⟩ := h.1 z hz
      split
      · rename_i hk; simp only [beq_iff_eq] at hk; rw [← hk] at hp
        exact ⟨_, rfl, Nat.le_trans (hle p hp) hr⟩
      · exact ⟨p, hp, hr⟩
    · cases List.mem_singleton.mp hz; simp
  · rw [Std.HashMap.getElem?_insert] at hp; split at hp
    · rename_i hk; cases hp; exact ⟨by simp, by simpa using hk⟩
    · obtain ⟨hm, hk⟩ := h.2 k p hp; exact ⟨List.mem_append_left _ hm, hk⟩

theorem mergeStep_inv {done : List Item} {m : Best} {x : Item} (h : Inv done m) :
    Inv (done ++ [x]) (mergeStep m x) := by
  unfold mergeStep; split
  · rename_i first y hy; split
    · exact inv_insert_stronger h fun p hp => by rw [hy] at hp; cases hp; exact before_rank ‹_›
    · refine ⟨fun z hz => ?_, fun k p hp => ⟨List.mem_append_left _ (h.2 k p hp).1, (h.2 k p hp).2⟩⟩
      rcases List.mem_append.mp hz with hz | hz
      · exact h.1 z hz
      · cases List.mem_singleton.mp hz; exact ⟨_, hy, not_before_rank ‹_›⟩
  · exact inv_insert_stronger h fun p hp => by simp_all

theorem foldl_inv : ∀ (ys done : List Item) (m : Best), Inv done m → Inv (done ++ ys) (ys.foldl mergeStep m)
  | [], _, _, h => by simpa using h
  | y :: ys, done, m, h => by simpa using foldl_inv ys (done ++ [y]) (mergeStep m y) (mergeStep_inv h)

theorem best_inv (xs : List Item) : Inv xs (best xs) := by simpa [best] using foldl_inv xs [] {} ⟨by simp, by simp⟩

theorem merge_strongest {xs : List Item} {x : Item} (h : x ∈ xs) :
    ∃ y ∈ mergeItems xs, y ∈ xs ∧ y.key = x.key ∧ y.rank ≤ x.rank := by
  obtain ⟨p, hp, hr⟩ := (best_inv xs).1 x h
  obtain ⟨hm, hk⟩ := (best_inv xs).2 x.key p hp
  refine ⟨p.2, ?_, hm, hk, hr⟩
  rw [mergeItems, List.mem_map]
  exact ⟨p, List.mem_mergeSort.mpr (List.mem_map.mpr
    ⟨(x.key, p), Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hp, rfl⟩), rfl⟩

def mergeNew (old new : List Item) : List Nat × List Nat :=
  let won := (mergeItems new).filter fun n => old.all fun h => h.key != n.key || n.rank < h.rank
  ((old.filter fun h => !won.any (·.key == h.key)).map (·.ix), won.map (·.ix))

theorem mergeNew_won {old new : List Item} {n : Item}
    (h : n ∈ (mergeItems new).filter fun n => old.all fun h => h.key != n.key || n.rank < h.rank) :
    ∀ o ∈ old, o.key = n.key → n.rank < o.rank := fun o ho hk => by
  have := (List.all_eq_true.mp (List.mem_filter.mp h).2) o ho; simp_all

/-! ## Caps & Multi-fill -/

def capStrong (tier : String) (capped : Bool) : String :=
  if capped && rank tier ≤ 1 then SUSPECT else tier

theorem capStrong_rank (tier : String) (capped : Bool) :
    rank tier ≤ rank (capStrong tier capped) ∧ (capped = true → 2 ≤ rank (capStrong tier capped)) := by
  unfold capStrong; cases capped <;> split <;> simp_all [rank, SUSPECT, CONFIRMED, DEFINITE] <;> omega

inductive Outcome where | same | notReached (why : String) | suspect | absent
  deriving DecidableEq

def Outcome.str : Outcome → String
  | .same => "same" | .notReached w => s!"not reached: {w}" | .suspect => "suspect" | .absent => "absent"

structure Run where
  fill : String := ""
  skipped : Option String
  stopped : Option String
  tiers : List (String × Json × String)

def distinctFills (runs : List Run) : Nat :=
  (runs.foldl (fun acc r => if r.fill.isEmpty || acc.contains r.fill then acc else r.fill :: acc) []).length

def Run.tierOf (r : Run) (kind : String) (line : Json) : Option String :=
  (r.tiers.reverse.find? fun (k, l, _) => k == kind && pyEq l line).map (·.2.2)

def outcome (kind : String) (line : Json) (r : Run) : Outcome :=
  match r.skipped, r.tierOf kind line == some DEFINITE, r.stopped with
  | some why, _, _ => .notReached why
  | none, true, _ => .same
  | none, false, some why => .notReached why
  | none, false, none => if r.tierOf kind line == some SUSPECT then .suspect else .absent

def multiFill (kind : String) (line : Json) (runs : List Run) : List Outcome × String :=
  let os := runs.map (outcome kind line)
  (os, if decide (2 ≤ distinctFills runs) && os.all (· == .same) then DEFINITE else SUSPECT)

theorem outcome_same {kind : String} {line : Json} {r : Run} (h : outcome kind line r = .same) :
    r.skipped = none ∧ r.tierOf kind line = some DEFINITE := by
  unfold outcome at h; split at h
  · cases h
  · exact ⟨‹_›, beq_iff_eq.mp ‹_›⟩
  · cases h
  · split at h <;> cases h

theorem multiFill_definite {kind : String} {line : Json} {runs : List Run}
    (h : (multiFill kind line runs).2 = DEFINITE) :
    2 ≤ distinctFills runs ∧ runs ≠ [] ∧ ∀ r ∈ runs, r.skipped = none ∧ r.tierOf kind line = some DEFINITE := by
  unfold multiFill at h; dsimp only at h; split at h
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_map, beq_iff_eq] at hc
    exact ⟨hc.1, fun hr => by simp [hr, distinctFills] at hc, fun r hr => outcome_same (hc.2 _ ⟨r, hr, rfl⟩)⟩
  · exact absurd h (by decide)

/-! ## `verdictcheck` -/

private def optField {α} (p : Json → Option α) (ty : String) (d : α) (j : Json) (k : String) : Except String α :=
  match jGet? j k with
  | none | some .null => pure d
  | some v => (p v).elim (throw s!"{k} is not {ty}: {v.compress}") pure

def arr := optField asArr? "a list" []
def optStr := optField (fun v => (asStr? v).map some) "a string or null" none

def items (l : List Json) : List Item :=
  l.zipIdx.map fun (x, i) => { ix := i, key := (get x "key").compress, rank := rank (jStr x "tier"), ord := get x "order" }

def run? (j : Json) : Except String Run := do
  let tiers ← (← arr j "tiers").mapM fun
    | .arr #[.str k, l, .str t] => pure (k, l, t)
    | v => throw s!"tier is not [kind, line, tier]: {v.compress}"
  pure { fill := (← optStr j "fill").getD "", skipped := ← optStr j "skipped", stopped := ← optStr j "stopped", tiers }

def answer? (op : String) (j : Json) : Option (Except String Json) :=
  match op with
  | "launch" => some do
    match intList (get j "grid"), intList (get j "tpt") with
    | some g, some t =>
      let threads ← match get j "kind" with
        | .str "threads" => pure true | .str "threadgroups" => pure false
        | .str k => throw s!"kind is not threads or threadgroups: {k}"
        | v => throw s!"kind is not threads or threadgroups: {v.compress}"
      pure (Json.mkObj [("losses", .arr ((gridLossAxes g t threads).map fun l => Json.mkObj [
        ("axis", .str (String.singleton ("xyz".toList.getD l.axis 'x'))), ("threads", .num l.threads),
        ("executed", .num l.ran), ("launched", .num l.groups), ("tier", .str DEFINITE)]).toArray)])
    | _, _ => throw "grid or tpt is not a list of integers"
  | "merge" => some do pure (Json.mkObj [("keep", jNatArr (merge (items (← arr j "findings"))))])
  | "merge_new" => some do
    let (o, n) := mergeNew (items (← arr j "old")) (items (← arr j "new"))
    pure (Json.mkObj [("old", jNatArr o), ("new", jNatArr n)])
  | "cap" => some do
    let ts ← (← arr j "findings").mapM fun x => match get x "tier", get x "cap" with
      | .str t, .bool c => pure (Json.str (capStrong t c))
      | _, _ => throw s!"finding is not a tier and a cap flag: {x.compress}"
    pure (Json.mkObj [("tiers", .arr ts.toArray)])
  | "multi_fill" => some do
    let runs ← (← arr j "runs").mapM run?
    let out ← (← arr j "findings").mapM fun
      | .arr #[.str k, l] => pure (multiFill k l runs)
      | v => throw s!"finding is not [kind, line]: {v.compress}"
    pure (Json.mkObj [("outcomes", .arr (out.map fun o => Json.arr (o.1.map (.str ·.str)).toArray).toArray),
      ("tiers", .arr (out.map fun o => Json.str o.2).toArray)])
  | _ => none

end AIRLean.Verdict.Select
