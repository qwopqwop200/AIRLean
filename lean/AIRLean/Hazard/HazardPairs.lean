import AIRLean.Hazard.CmdOrderExact
import AIRLean.Hazard.HazardRules

/-!
# The candidate pairs of the inter-dispatch checker, enumerated in Lean

The checker needs the pairs of GPU operations on one buffer that nothing orders; a pair
wrongly found ordered is never checked, so a race could hide. Lean enumerates them from the trace and the per-binding observations (`Obs`):

* `Cand` is the specification of a candidate: two operations, `a` encoded first, binding buffer
  `u`, both in committed command buffers, both may access it, one may write it and not both
  only read it (the AIR facts of `HazardBind.raceMode`), not two MLX fence kernels on their fence
  word;
* `pairs` reports every candidate that `quick` (cheap sufficient conditions for "ordered") does
  not settle, with `verdictFast`'s answer unless that answer is "ordered" (past a budget of
  full verdicts: undecided);
* **`pairs_complete`**: every candidate whose `CmdOrder.verdict` is not "ordered" is reported
  (unless the output was cut at its cap, which the executable says). The proof uses
  `quick_ordered` (each cheap condition is a real ordering: a barrier, a tracked buffer, a path
  of `GE` edges, a completion the program saw before the commit or before a host step that
  leads on) and `verdictFast_ordered`.

`quick`'s path tests need `Oracle`, tables over the graph: chains of encoders, each one or two
edges after the one before, with, for every node, the latest element of each chain that has a
path to it (`lab`); a few hubs with what they reach and what reaches them (the generous graph is
mostly one strongly connected component); for every node the earliest completion the program
saw among the encoders it reaches (`hop`) and the latest host step that reaches it (`last`).
Only what each entry says is trusted (`Oracle.Ok`, kept by every update); the greedy chains,
the hubs and the depth-first order only make the tables complete, which speed needs and
soundness does not. The host-race skip of an MLX fence word is `hostTierW`.
-/

namespace AIRLean.HazardPairs
open Std AIRLean.CmdOrder AIRLean.CmdOrder.Exact

/-! ## The specification -/

/-- Observations per binding (`HazardBind.raceMode`): for operation `n` and buffer `u` a code,
`0` when `n` cannot access `u`, else `1` + `2` if it may write it (its declared access, Metal's
rule) + `4` if the AIR shows it only reads it (absent: `3`); the fence word of each MLX fence
kernel (`HazardBind.fenceOf`). -/
structure Obs where
  mode : HashMap (Nat × Nat) Nat
  fword : HashMap Nat Nat

def Obs.code (x : Obs) (o : Op) (u : Nat) : Nat := x.mode.getD (o.n, u) 3
def Obs.acc (x : Obs) (o : Op) (u : Nat) : Bool := x.code o u != 0
def Obs.w (x : Obs) (o : Op) (u : Nat) : Bool := x.code o u / 2 % 2 == 1
def Obs.r (x : Obs) (o : Op) (u : Nat) : Bool := x.code o u / 4 % 2 == 1

/-- `o`'s command buffer is known and was never committed (`order._uncommitted`): it never ran. -/
def Dead (t : Trace) (o : Op) : Prop := ∃ c ∈ (t.cb o.cb).toList, c.commit = none

/-- **A candidate pair** (with the AIR prefilter of `races.check_races`). -/
def Cand (t : Trace) (x : Obs) (a b : Op) (u : Nat) : Prop :=
  a ∈ t.ops ∧ b ∈ t.ops ∧ a.n < b.n ∧ u ∈ a.bufs ∧ u ∈ b.bufs ∧ ¬ Dead t a ∧ ¬ Dead t b ∧
    x.acc a u ∧ x.acc b u ∧ (x.w a u ∨ x.w b u) ∧ ¬ (x.r a u ∧ x.r b u) ∧
    ¬ (x.fword[a.n]? = some u ∧ x.fword[b.n]? = some u)

/-! ## Chains of encoders -/

/-- An edge of the graph. -/
def E (g : Graph) (x y : Node) : Prop := y ∈ g.succ.getD x []

/-- Encoder `b` is one or two edges after encoder `a`. -/
def hop2 (g : Graph) (a b : Nat) : Bool :=
  (g.succ.getD (.enc a) []).contains (.enc b) ||
    (g.succ.getD (.enc a) []).any fun z => (g.succ.getD z []).contains (.enc b)

/-- Each encoder of the list is one or two edges after the one before. -/
def chainOk (g : Graph) : List Nat → Bool
  | a :: b :: l => hop2 g a b && chainOk g (b :: l)
  | _ => true

theorem hop2_plus {g : Graph} {a b : Nat} (h : hop2 g a b = true) : Plus (E g) (.enc a) (.enc b) := by
  unfold hop2 at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact Plus.single (List.elem_iff.mp h)
  · obtain ⟨z, hz, hzb⟩ := List.any_eq_true.mp h
    exact Plus.tail (Plus.single hz) (List.elem_iff.mp hzb)

theorem chainOk_star {g : Graph} : ∀ {l : List Nat} {i j : Nat} {x y : Nat}, chainOk g l = true →
    l[i]? = some x → l[j]? = some y → i ≤ j → Star (E g) (.enc x) (.enc y)
  | [], _, _, _, _, _, hx, _, _ => by simp at hx
  | [a], i, j, x, y, _, hx, hy, _ => by
    cases i <;> cases j <;> simp_all
    exact Star.refl _
  | a :: b :: l, i, j, x, y, hc, hx, hy, hij => by
    simp only [chainOk, Bool.and_eq_true] at hc
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
      subst hx
      cases j with
      | zero => simp at hy; subst hy; exact Star.refl _
      | succ j =>
        rw [List.getElem?_cons_succ] at hy
        exact Star.trans (hop2_plus hc.1).star (chainOk_star hc.2 (i := 0) (by simp) hy (Nat.zero_le _))
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        rw [List.getElem?_cons_succ] at hx hy
        exact chainOk_star hc.2 hx hy (by omega)

theorem star_plus {β : Type} {r : β → β → Prop} {a b c : β} (h1 : Star r a b) (h2 : Plus r b c) :
    Plus r a c := by
  induction h1 generalizing c with
  | refl => exact h2
  | tail _ hr ih => exact ih (Plus.trans (Plus.single hr) h2)

/-- The least element (`none`: empty). -/
def minOf (l : List Nat) : Option Nat :=
  l.foldl (fun m x => some (match m with | some y => min x y | none => x)) none

theorem minOf_mem : ∀ (l : List Nat) (m : Option Nat) (h : Nat),
    l.foldl (fun m x => some (match m with | some y => min x y | none => x)) m = some h →
      m = some h ∨ h ∈ l
  | [], _, _, hm => Or.inl hm
  | x :: l, m, h, hm => by
    rw [List.foldl_cons] at hm
    rcases minOf_mem l _ h hm with hm | hm
    · cases m with
      | none => cases hm; exact Or.inr List.mem_cons_self
      | some y =>
        simp only [Option.some.injEq] at hm
        rcases Nat.le_total x y with hle | hle
        · rw [Nat.min_eq_left hle] at hm; subst hm; exact Or.inr List.mem_cons_self
        · rw [Nat.min_eq_right hle] at hm; subst hm; exact Or.inl rfl
    · exact Or.inr (List.mem_cons_of_mem _ hm)

/-- The chains, each encoder's place in them, and for every node `x` and chain `c` the
labels `lab x c = j + 1`: element `j` of chain `c` has a path to `x` (`0`: none known). -/
structure Oracle where
  chains : Array (List Nat)
  pos : HashMap Nat (Nat × Nat)
  lab : HashMap Node (Array Nat)
  hop : HashMap Node (Nat × Nat)
  last : HashMap Node Nat
  hubs : Array (HashSet Node × HashSet Node)

/-- A hub: `F` holds nodes it reaches, `B` nodes that reach it. -/
def HubOk (g : Graph) (F B : HashSet Node) : Prop :=
  ∃ r, (∀ y, F.contains y = true → Star (E g) r y) ∧ ∀ y, B.contains y = true → Star (E g) y r

/-- `hop x = (h, c)`: an encoder of command buffer `c` that the program saw done at `h` can be
reached from node `x`. -/
def HopQ (g : Graph) (ix : Index) (x : Node) (p : Nat × Nat) : Prop :=
  ∃ y i, Star (E g) x (.enc y) ∧ ix.enc[y]? = some i ∧ i.cb = p.2 ∧ p.1 ∈ ix.host.getD p.2 []

/-- What the oracle's answers rest on. -/
def Oracle.Ok (g : Graph) (ix : Index) (O : Oracle) : Prop :=
  (∀ e c k : Nat, O.pos[e]? = some (c, k) →
    ∃ l : List Nat, O.chains[c]? = some l ∧ l[k]? = some e ∧ chainOk g l = true) ∧
  (∀ (x : Node) (c j : Nat), (O.lab.getD x #[]).getD c 0 = j + 1 →
    ∃ l e, O.chains[c]? = some l ∧ l[j]? = some e ∧ Plus (E g) (.enc e) x) ∧
  (∀ x p, O.hop[x]? = some p → HopQ g ix x p) ∧
  (∀ x s, O.last[x]? = some s → Plus (E g) (.step s) x) ∧
  ∀ (i : Nat) F B, O.hubs[i]? = some (F, B) → HubOk g F B

/-- Encoder `e` has a path to the node whose labels are `lb`. -/
def Oracle.reaches (O : Oracle) (lb : Array Nat) (e : Nat) : Bool :=
  match O.pos[e]? with
  | some (c, k) => decide (k < lb.getD c 0)
  | none => false

theorem Oracle.reaches_plus {g : Graph} {ix : Index} {O : Oracle} (hO : O.Ok g ix) {e1 e2 : Nat}
    (h : O.reaches (O.lab.getD (.enc e2) #[]) e1 = true) : Plus (E g) (.enc e1) (.enc e2) := by
  unfold Oracle.reaches at h
  split at h
  · rename_i c k hp
    simp only [decide_eq_true_eq] at h
    obtain ⟨l, hl, hk, hc⟩ := hO.1 _ _ _ hp
    obtain ⟨j, hj⟩ : ∃ j, (O.lab.getD (.enc e2) #[]).getD c 0 = j + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (by omega)).symm⟩
    obtain ⟨l', e, hl', hje, hp'⟩ := hO.2.1 _ _ _ hj
    rw [hl] at hl'; cases hl'
    exact star_plus (chainOk_star hc hk hje (by omega)) hp'
  · cases h

/-! ### Building the oracle -/

/-- Pointwise maximum. -/
def amax (a b : Array Nat) : Array Nat :=
  Array.ofFn (n := max a.size b.size) fun i => max (a.getD i 0) (b.getD i 0)

theorem amax_getD (a b : Array Nat) (i : Nat) : (amax a b).getD i 0 = max (a.getD i 0) (b.getD i 0) := by
  unfold amax
  by_cases hi : i < max a.size b.size
  · simp [Array.getD, hi]
  · have ha : ¬ i < a.size := by omega
    have hb : ¬ i < b.size := by omega
    simp [Array.getD, hi, ha, hb]

/-- `a` with entry `c` raised to at least `v`. -/
def bump (a : Array Nat) (c v : Nat) : Array Nat :=
  Array.ofFn (n := max a.size (c + 1)) fun i => if i.val = c then max (a.getD i 0) v else a.getD i 0

theorem bump_getD (a : Array Nat) (c v i : Nat) :
    (bump a c v).getD i 0 = if i = c then max (a.getD i 0) v else a.getD i 0 := by
  unfold bump
  by_cases hi : i < max a.size (c + 1)
  · simp [Array.getD, hi]
  · have ha : ¬ i < a.size := by omega
    have hc : i ≠ c := by omega
    simp [Array.getD, hi, ha, hc]

/-- One predecessor `y`'s contribution to a node's labels: its labels, and its own place. -/
def addPred (pos : HashMap Nat (Nat × Nat)) (L : HashMap Node (Array Nat)) (acc : Array Nat)
    (y : Node) : Array Nat :=
  let acc := amax acc (L.getD y #[])
  match y with
  | .enc e => match pos[e]? with
    | some (c, k) => bump acc c (k + 1)
    | none => acc
  | _ => acc

/-- One update of node `x`'s labels from its predecessors'. -/
def labStep (g : Graph) (pos : HashMap Nat (Nat × Nat)) (L : HashMap Node (Array Nat)) (x : Node) :
    HashMap Node (Array Nat) :=
  L.insert x ((g.pred.getD x []).foldl (addPred pos L) #[])

/-- Every label is backed by a path. -/
def LabOk (g : Graph) (cs : Array (List Nat)) (x : Node) (a : Array Nat) : Prop :=
  ∀ c j : Nat, a.getD c 0 = j + 1 → ∃ l e, cs[c]? = some l ∧ l[j]? = some e ∧ Plus (E g) (.enc e) x

def LabInv (g : Graph) (cs : Array (List Nat)) (L : HashMap Node (Array Nat)) : Prop :=
  ∀ x, LabOk g cs x (L.getD x #[])

theorem labOk_amax {g : Graph} {cs : Array (List Nat)} {x : Node} {a b : Array Nat}
    (ha : LabOk g cs x a) (hb : LabOk g cs x b) : LabOk g cs x (amax a b) := by
  intro c j h
  rw [amax_getD] at h
  rcases Nat.le_total (a.getD c 0) (b.getD c 0) with hle | hle
  · rw [Nat.max_eq_right hle] at h; exact hb c j h
  · rw [Nat.max_eq_left hle] at h; exact ha c j h

theorem labStep_inv {g : Graph} {cs : Array (List Nat)} {pos : HashMap Nat (Nat × Nat)}
    (hpred : ∀ x y, y ∈ g.pred.getD x [] → E g y x)
    (hpos : ∀ e c k : Nat, pos[e]? = some (c, k) → ∃ l : List Nat, cs[c]? = some l ∧ l[k]? = some e)
    {L : HashMap Node (Array Nat)} (hL : LabInv g cs L) (x : Node) : LabInv g cs (labStep g pos L x) := by
  have hfold : ∀ (ys : List Node) (acc : Array Nat), (∀ y ∈ ys, E g y x) → LabOk g cs x acc →
      LabOk g cs x (ys.foldl (addPred pos L) acc) := by
    intro ys
    induction ys with
    | nil => intro acc _ h; exact h
    | cons y ys ih =>
      intro acc hys hacc
      rw [List.foldl_cons]
      apply ih _ (fun z hz => hys z (List.mem_cons_of_mem _ hz))
      have hy := hys y List.mem_cons_self
      have h1 : LabOk g cs x (amax acc (L.getD y #[])) := by
        apply labOk_amax hacc
        intro c j h
        obtain ⟨l, e, hl, he, hp⟩ := hL y c j h
        exact ⟨l, e, hl, he, Plus.tail hp hy⟩
      unfold addPred
      dsimp only
      split
      · rename_i e
        split
        · rename_i c k hp
          intro c' j h
          rw [bump_getD] at h
          split at h
          · rename_i hc
            subst hc
            rcases Nat.le_total ((amax acc (L.getD (.enc e) #[])).getD c' 0) (k + 1) with hle | hle
            · rw [Nat.max_eq_right hle] at h
              cases h
              obtain ⟨l, hl, hk⟩ := hpos _ _ _ hp
              exact ⟨l, e, hl, hk, Plus.single hy⟩
            · rw [Nat.max_eq_left hle] at h; exact h1 c' j h
          · exact h1 c' j h
        · exact h1
      · exact h1
  intro z
  unfold labStep
  rw [HashMap.getD_insert]
  split
  · rename_i hxz
    have hxz : x = z := beq_iff_eq.mp hxz
    subst hxz
    exact hfold _ _ (fun y hy => hpred _ _ hy) (fun c j h => by simp [Array.getD] at h)
  · exact hL z

theorem labPass_inv {g : Graph} {cs : Array (List Nat)} {pos : HashMap Nat (Nat × Nat)}
    (hpred : ∀ x y, y ∈ g.pred.getD x [] → E g y x)
    (hpos : ∀ e c k : Nat, pos[e]? = some (c, k) → ∃ l : List Nat, cs[c]? = some l ∧ l[k]? = some e) :
    ∀ (order : List Node) (L : HashMap Node (Array Nat)), LabInv g cs L →
      LabInv g cs (order.foldl (labStep g pos) L)
  | [], _, hL => hL
  | x :: order, _, hL => labPass_inv hpred hpos order _ (labStep_inv hpred hpos hL x)

/-- Depth-first postorder of the nodes reachable from `roots` (iterative; `fuel` bounds the
steps). -/
def dfs (g : Graph) : Nat → List Node → List (Node × List Node) → HashSet Node → Array Node →
    Array Node
  | 0, _, _, _, out => out
  | _ + 1, [], [], _, out => out
  | f + 1, r :: rs, [], seen, out =>
    if seen.contains r then dfs g f rs [] seen out
    else dfs g f rs [(r, g.succ.getD r [])] (seen.insert r) out
  | f + 1, rs, (x, []) :: st, seen, out => dfs g f rs st seen (out.push x)
  | f + 1, rs, (x, y :: ys) :: st, seen, out =>
    if seen.contains y then dfs g f rs ((x, ys) :: st) seen out
    else dfs g f rs ((y, g.succ.getD y []) :: (x, ys) :: st) (seen.insert y) out

/-- `Graph`'s nodes in postorder: outside cycles every node comes after its successors (only
the speed of the labels and hops depends on it). -/
def post (g : Graph) : List Node :=
  let nodes : List Node := g.succ.toList.map (·.1) ++ g.pred.toList.map (·.1)
  let edges := g.succ.fold (fun n _ l => n + l.length) 0
  (dfs g (2 * nodes.length + edges + 1) nodes [] ∅ #[]).toList

/-- Greedy chains over the encoders in creation order: each joins a chain whose last encoder is
one or two edges before it, or starts one (checked afterwards by `chainOk`). -/
def greedy (g : Graph) (encs : List Nat) : Array (List Nat) :=
  let step := fun (st : Array (List Nat) × HashMap Nat Nat) (e : Nat) =>
    let ps := g.pred.getD (.enc e) []
    let cand := (ps ++ ps.flatMap fun z => g.pred.getD z []).findSome? fun z =>
      match z with
      | .enc p => st.2[p]?.map (p, ·)
      | _ => none
    match cand with
    | some (p, c) => (st.1.modify c (e :: ·), (st.2.erase p).insert e c)
    | none => (st.1.push [e], st.2.insert e st.1.size)
  ((encs.foldl step (#[], ∅)).1).map List.reverse

/-- The place of each encoder in the chains. -/
def posOf (cs : Array (List Nat)) : HashMap Nat (Nat × Nat) :=
  table (cs.toList.zipIdx.flatMap fun p => p.1.zipIdx.map fun q => (q.1, (p.2, q.2)))

theorem posOf_spec {cs : Array (List Nat)} {e c k : Nat} (h : (posOf cs)[e]? = some (c, k)) :
    ∃ l : List Nat, cs[c]? = some l ∧ l[k]? = some e := by
  unfold posOf at h
  rw [table_get] at h
  have hm := lookup_mem _ _ _ h
  obtain ⟨p, hp, hq⟩ := List.mem_flatMap.mp hm
  obtain ⟨q, hq', he⟩ := List.mem_map.mp hq
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  refine ⟨p.1, ?_, List.mem_zipIdx_iff_getElem?.mp hq'⟩
  rw [← Array.getElem?_toList]; exact List.mem_zipIdx_iff_getElem?.mp hp

/-! ### The host hops -/

/-- The pair with the earlier time. -/
def better : Option (Nat × Nat) → Option (Nat × Nat) → Option (Nat × Nat)
  | some p, some q => if q.1 < p.1 then some q else some p
  | none, q => q
  | p, none => p

theorem better_cases {a b : Option (Nat × Nat)} {r : Nat × Nat} (h : better a b = some r) :
    a = some r ∨ b = some r := by
  unfold better at h
  split at h
  · split at h <;> simp_all
  · exact Or.inr h
  · exact Or.inl h

/-- Node `x`'s own host hop: the first time the program saw its encoder's command buffer done. -/
def ownHop (ix : Index) : Node → Option (Nat × Nat)
  | .enc e => match ix.enc[e]? with
    | some i => (minOf (ix.host.getD i.cb [])).map (·, i.cb)
    | none => none
  | _ => none

/-- One update of node `x`'s host hop from its own and its successors'. -/
def hopStep (g : Graph) (ix : Index) (H : HashMap Node (Nat × Nat)) (x : Node) :
    HashMap Node (Nat × Nat) :=
  match (g.succ.getD x []).foldl (fun acc y => better acc H[y]?) (ownHop ix x) with
  | some p => H.insert x p
  | none => H

def HopInv (g : Graph) (ix : Index) (H : HashMap Node (Nat × Nat)) : Prop :=
  ∀ x p, H[x]? = some p → HopQ g ix x p

theorem hopStep_inv {g : Graph} {ix : Index} {H : HashMap Node (Nat × Nat)} (hH : HopInv g ix H)
    (x : Node) : HopInv g ix (hopStep g ix H x) := by
  have hfold : ∀ (ys : List Node) (acc : Option (Nat × Nat)), (∀ y ∈ ys, E g x y) →
      (∀ p, acc = some p → HopQ g ix x p) →
      ∀ p, ys.foldl (fun acc y => better acc H[y]?) acc = some p → HopQ g ix x p := by
    intro ys
    induction ys with
    | nil => intro acc _ h p hp; exact h p hp
    | cons y ys ih =>
      intro acc hys hacc p hp
      rw [List.foldl_cons] at hp
      refine ih _ (fun z hz => hys z (List.mem_cons_of_mem _ hz)) (fun q hq => ?_) p hp
      rcases better_cases hq with hq | hq
      · exact hacc q hq
      · obtain ⟨z, i, hz, hi, hc, hh⟩ := hH y q hq
        exact ⟨z, i, Star.head (hys y List.mem_cons_self) hz, hi, hc, hh⟩
  have hown : ∀ p, ownHop ix x = some p → HopQ g ix x p := by
    intro p hp
    unfold ownHop at hp
    split at hp
    · rename_i e
      split at hp
      · rename_i i hi
        obtain ⟨h, hm, rfl⟩ := Option.map_eq_some_iff.mp hp
        exact ⟨e, i, Star.refl _, hi, rfl, (minOf_mem _ none h hm).resolve_left (by simp)⟩
      · cases hp
    · cases hp
  intro z p h
  unfold hopStep at h
  generalize hq : (g.succ.getD x []).foldl (fun acc y => better acc H[y]?) (ownHop ix x) = r at h
  cases r with
  | none => exact hH z p h
  | some q =>
    simp only at h
    rw [HashMap.getElem?_insert] at h
    split at h
    · rename_i hxz
      have hxz : x = z := beq_iff_eq.mp hxz
      subst hxz
      cases h
      exact hfold _ _ (fun y hy => hy) hown _ hq
    · exact hH z p h

theorem hopPass_inv {g : Graph} {ix : Index} :
    ∀ (order : List Node) (H : HashMap Node (Nat × Nat)), HopInv g ix H →
      HopInv g ix (order.foldl (hopStep g ix) H)
  | [], _, hH => hH
  | x :: order, _, hH => hopPass_inv order _ (hopStep_inv hH x)

/-- The later of two times. -/
def later : Option Nat → Option Nat → Option Nat
  | some a, some b => some (max a b)
  | none, b => b
  | a, none => a

theorem later_cases {a b : Option Nat} {r : Nat} (h : later a b = some r) : a = some r ∨ b = some r := by
  unfold later at h
  split at h
  · rename_i a b
    simp only [Option.some.injEq] at h
    subst h
    rcases Nat.le_total a b with hle | hle
    · rw [Nat.max_eq_right hle]; exact Or.inr rfl
    · rw [Nat.max_eq_left hle]; exact Or.inl rfl
  · exact Or.inr h
  · exact Or.inl h

def stepOf : Node → Option Nat
  | .step s => some s
  | _ => none

/-- One update of node `x`'s last host step (the latest step with a path to `x`) from its
predecessors'. -/
def lastStep (g : Graph) (L : HashMap Node Nat) (x : Node) : HashMap Node Nat :=
  match (g.pred.getD x []).foldl (fun acc y => later (later acc (stepOf y)) L[y]?) none with
  | some s => L.insert x s
  | none => L

def LastInv (g : Graph) (L : HashMap Node Nat) : Prop := ∀ x s, L[x]? = some s → Plus (E g) (.step s) x

theorem lastStep_inv {g : Graph} (hpred : ∀ x y, y ∈ g.pred.getD x [] → E g y x)
    {L : HashMap Node Nat} (hL : LastInv g L) (x : Node) : LastInv g (lastStep g L x) := by
  have hfold : ∀ (ys : List Node) (acc : Option Nat), (∀ y ∈ ys, E g y x) →
      (∀ s, acc = some s → Plus (E g) (.step s) x) →
      ∀ s, ys.foldl (fun acc y => later (later acc (stepOf y)) L[y]?) acc = some s →
        Plus (E g) (.step s) x := by
    intro ys
    induction ys with
    | nil => intro acc _ h s hs; exact h s hs
    | cons y ys ih =>
      intro acc hys hacc s hs
      rw [List.foldl_cons] at hs
      refine ih _ (fun z hz => hys z (List.mem_cons_of_mem _ hz)) (fun q hq => ?_) s hs
      have hy := hys y List.mem_cons_self
      rcases later_cases hq with hq | hq
      · rcases later_cases hq with hq | hq
        · exact hacc q hq
        · cases y with
          | step s' => cases hq; exact Plus.single hy
          | _ => cases hq
      · exact Plus.tail (hL y q hq) hy
  intro z s h
  unfold lastStep at h
  generalize hq : (g.pred.getD x []).foldl (fun acc y => later (later acc (stepOf y)) L[y]?) none = r at h
  cases r with
  | none => exact hL z s h
  | some q =>
    simp only at h
    rw [HashMap.getElem?_insert] at h
    split at h
    · rename_i hxz
      have hxz : x = z := beq_iff_eq.mp hxz
      subst hxz
      cases h
      exact hfold _ _ (fun y hy => hpred _ _ hy) (fun _ h => by cases h) _ hq
    · exact hL z s h

theorem lastPass_inv {g : Graph} (hpred : ∀ x y, y ∈ g.pred.getD x [] → E g y x) :
    ∀ (order : List Node) (L : HashMap Node Nat), LastInv g L → LastInv g (order.foldl (lastStep g) L)
  | [], _, hL => hL
  | x :: order, _, hL => lastPass_inv hpred order _ (lastStep_inv hpred hL x)

/-- The hub at node `r`: what it reaches and what reaches it. -/
def hubOf (g : Graph) (r : Node) : Option (HashSet Node × HashSet Node) :=
  match reach g.succ g.fuel [r], reach g.pred g.fuel [r] with
  | .ok F, .ok B => some (F, B)
  | _, _ => none

theorem hubOf_ok {g : Graph} (hpred : ∀ x y, y ∈ g.pred.getD x [] → E g y x) {r : Node}
    {F B : HashSet Node} (h : hubOf g r = some (F, B)) : HubOk g F B := by
  unfold hubOf at h
  split at h
  · rename_i F' B' hF hB
    cases h
    refine ⟨r, fun y hy => ?_, fun y hy => ?_⟩
    · obtain ⟨z, hz, hzy⟩ := reach_sub _ hF y hy
      rw [List.mem_singleton.mp hz] at hzy
      exact hzy
    · obtain ⟨z, hz, hzy⟩ := reach_sub _ hB y hy
      rw [List.mem_singleton.mp hz] at hzy
      exact Star.flip (Star.mono (fun a b h => hpred a b h) hzy)
  · cases h

/-- At most this many hubs: encoders spread over the creation order. -/
def maxHubs : Nat := 8

def hubsOf (g : Graph) (encs : List Nat) : List (HashSet Node × HashSet Node) :=
  let k := encs.length / maxHubs + 1
  (encs.zipIdx.filterMap fun p => if p.2 % k == 0 then hubOf g (.enc p.1) else none)

/-- At most this many chains get labels (the longest). -/
def maxChains : Nat := 64

/-- The oracle of graph `g` (`encs`: the encoders in creation order). -/
def oracle (g : Graph) (ix : Index) (encs : List Nat) : Oracle :=
  let cs := (((greedy g encs).qsort (fun a b => b.length < a.length)).toList.take maxChains).filter
    (chainOk g) |>.toArray
  let pos := posOf cs
  let back := post g
  let order := back.reverse
  { chains := cs, pos := pos,
    lab := order.foldl (labStep g pos) (order.foldl (labStep g pos) ∅),
    hop := back.foldl (hopStep g ix) (back.foldl (hopStep g ix) ∅),
    last := order.foldl (lastStep g) (order.foldl (lastStep g) ∅),
    hubs := (hubsOf g encs).toArray }

theorem oracle_ok (g : Graph) (ix : Index) (encs : List Nat)
    (hpred : ∀ x y, y ∈ g.pred.getD x [] → E g y x) : (oracle g ix encs).Ok g ix := by
  unfold oracle
  dsimp only
  generalize hcs : (((greedy g encs).qsort (fun a b => b.length < a.length)).toList.take maxChains).filter
    (chainOk g) = L
  have hok : ∀ l ∈ L, chainOk g l = true := by
    intro l hl; rw [← hcs] at hl; exact (List.mem_filter.mp hl).2
  have hpos := fun e c k (h : (posOf L.toArray)[e]? = some (c, k)) => posOf_spec h
  refine ⟨fun e c k h => ?_, ?_, ?_, ?_, fun i F B h => ?_⟩
  · obtain ⟨l, hl, hk⟩ := hpos e c k h
    refine ⟨l, hl, hk, hok l ?_⟩
    rw [← Array.getElem?_toList] at hl
    simpa using List.mem_of_getElem? hl
  · intro x
    apply labPass_inv hpred hpos
    apply labPass_inv hpred hpos
    intro x c j h; simp [Array.getD] at h
  · apply hopPass_inv
    apply hopPass_inv
    intro x p h; simp at h
  · apply lastPass_inv hpred
    apply lastPass_inv hpred
    intro x s h; simp at h
  · simp only [List.getElem?_toArray] at h
    have hm := List.mem_of_getElem? h
    unfold hubsOf at hm
    obtain ⟨p, _, hp⟩ := List.mem_filterMap.mp hm
    split at hp
    · exact hubOf_ok hpred hp
    · cases hp

/-! ## The cheap orderings -/

section Quick
variable (t : Trace) (ix : Index) (O : Oracle)

/-- One operation's use of one buffer, with what the pair check reads. -/
structure Use where
  o : Op
  w : Bool                -- `Obs.w`
  r : Bool                -- `Obs.r`
  fw : Bool               -- an MLX fence kernel on its fence word
  cb : Option CBInfo      -- its command buffer
  ei : Option EncInfo     -- its encoder
  nb : Option Nat         -- the first buffers-scope barrier of its encoder after it
  hh : Option (Nat × Nat) -- `Oracle.hop` of its encoder
  ls : Option Nat         -- `Oracle.last` of its encoder
  hb : List Nat           -- the hubs its encoder reaches
  hf : List Nat           -- the hubs that reach its encoder
  lb : Array Nat          -- its encoder's labels
  cs : List (Nat × Nat)   -- its encoder's indirect command buffer calls (`IcbCall`: lo, hi)

/-- Metal 3 buffers-scope barriers by encoder, textures-scope barriers by encoder, resource
barriers by (encoder, resource). -/
def bufBars : HashMap Nat (List Nat) :=
  group ((t.barriers.filter fun br => !br.m4 && br.buffers).map fun br => (br.enc, br.n))

def texBars : HashMap Nat (List Nat) :=
  group ((t.barriers.filter fun br => !br.m4 && br.textures).map fun br => (br.enc, br.n))

/-- The indirect command buffer calls by encoder. -/
def callsBy : HashMap Nat (List (Nat × Nat)) :=
  group (t.calls.map fun c => (c.enc, (c.lo, c.hi)))

def resBars : HashMap (Nat × Nat) (List Nat) :=
  group ((t.barriers.filter (!·.m4)).flatMap fun br => br.res.map fun u => ((br.enc, u), br.n))

def mkUse (t : Trace) (ix : Index) (O : Oracle) (x : Obs) (bb tb : HashMap Nat (List Nat))
    (cl : HashMap Nat (List (Nat × Nat))) (o : Op) (u : Nat) : Use :=
  let ei := ix.enc[o.enc]?
  let sb := if t.isTex u then tb else bb
  { o := o, w := x.w o u, r := x.r o u, fw := x.fword[o.n]? == some u, cb := ix.cb[o.cb]?, ei := ei,
    nb := minOf ((sb.getD o.enc []).filter (o.n < ·)),
    hh := O.hop[(Node.enc o.enc)]?, ls := O.last[(Node.enc o.enc)]?,
    hb := (List.range O.hubs.size).filter fun i => (O.hubs[i]?.map (·.2.contains (.enc o.enc))).getD false,
    hf := (List.range O.hubs.size).filter fun i => (O.hubs[i]?.map (·.1.contains (.enc o.enc))).getD false,
    lb := O.lab.getD (.enc o.enc) #[], cs := cl.getD o.enc [] }

/-- `IntraOrdered`, from the tables. -/
def intra (rb : HashMap (Nat × Nat) (List Nat)) (a b : Use) (u : Nat) : Bool :=
  match a.ei with
  | some i => !i.compute || (!i.concurrent && !a.cs.any fun (lo, hi) => lo ≤ a.o.n && b.o.n ≤ hi) ||
      a.nb.any (· < b.o.n) ||
      (rb.getD (a.o.enc, u) []).any fun n => decide (a.o.n < n ∧ n < b.o.n)
  | none => true

/-- `Shortcut`, from the tables. -/
def short (a b : Use) (u : Nat) : Bool :=
  !t.untracked u && !a.cb.any (·.mtl4) && !a.ei.any (·.mtl4) &&
    !b.cb.any (·.mtl4) && !b.ei.any (·.mtl4) &&
    (a.o.cb == b.o.cb ||
      match a.cb, b.cb with
      | some ca, some cb => ca.q != 0 && ca.q == cb.q
      | _, _ => false)

/-- `a`'s encoder reaches one whose command buffer the program saw done before `b`'s was
committed. -/
def hop (a b : Use) : Bool :=
  match a.hh, b.cb.bind (·.commit) with
  | some (h, c), some k => c != b.o.cb && decide (h < k)
  | _, _ => false

/-- ... or before a host step that reaches `b`. -/
def hopStep2 (a b : Use) : Bool :=
  match a.hh, b.ls with
  | some (h, c), some s => c != b.o.cb && decide (h < s)
  | _, _ => false

/-- **Cheap sufficient conditions for "ordered"** (`quick_ordered`). -/
def quick (rb : HashMap (Nat × Nat) (List Nat)) (a b : Use) (u : Nat) : Bool :=
  if a.o.enc == b.o.enc then intra rb a b u
  else short t a b u || O.reaches b.lb a.o.enc || a.hb.any (b.hf.contains ·) || hop a b ||
    hopStep2 a b

end Quick

section QuickProof
variable (t : Trace) (mw : Op → Nat → Bool) (x : Obs)

theorem minAbove_spec {l : List Nat} {n h : Nat} (hm : minOf (l.filter (n < ·)) = some h) :
    h ∈ l ∧ n < h := by
  rcases minOf_mem _ none h hm with hm | hm
  · cases hm
  · have := List.mem_filter.mp hm; simpa using this

theorem mem_bufBars {e n : Nat} (h : n ∈ (bufBars t).getD e []) :
    ∃ br ∈ t.barriers, br.enc = e ∧ br.m4 = false ∧ br.buffers = true ∧ br.n = n := by
  have h' := mem_group.mp h
  obtain ⟨br, hbr, he⟩ := List.mem_map.mp h'
  simp only [Prod.mk.injEq] at he
  obtain ⟨hbe, hbn⟩ := he
  obtain ⟨hbr1, hbr2⟩ := List.mem_filter.mp hbr
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hbr2
  exact ⟨br, hbr1, hbe, hbr2.1, hbr2.2, hbn⟩

theorem mem_texBars {e n : Nat} (h : n ∈ (texBars t).getD e []) :
    ∃ br ∈ t.barriers, br.enc = e ∧ br.m4 = false ∧ br.textures = true ∧ br.n = n := by
  have h' := mem_group.mp h
  obtain ⟨br, hbr, he⟩ := List.mem_map.mp h'
  simp only [Prod.mk.injEq] at he
  obtain ⟨hbe, hbn⟩ := he
  obtain ⟨hbr1, hbr2⟩ := List.mem_filter.mp hbr
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hbr2
  exact ⟨br, hbr1, hbe, hbr2.1, hbr2.2, hbn⟩

theorem mem_resBars {e u n : Nat} (h : n ∈ (resBars t).getD (e, u) []) :
    ∃ br ∈ t.barriers, br.enc = e ∧ br.m4 = false ∧ u ∈ br.res ∧ br.n = n := by
  have h' := mem_group.mp h
  obtain ⟨br, hbr, hm⟩ := List.mem_flatMap.mp h'
  obtain ⟨hbr1, hbr2⟩ := List.mem_filter.mp hbr
  obtain ⟨u', hu', he⟩ := List.mem_map.mp hm
  simp only [Prod.mk.injEq] at he
  obtain ⟨⟨hbe, rfl⟩, hbn⟩ := he
  exact ⟨br, hbr1, hbe, by simpa using hbr2, hu', hbn⟩

/-- The graph's edges are `GE`'s. -/
theorem E_ge (hwf : wfB t = true) (hok : trackedOk t (index t) = true) {y z : Node}
    (h : E (graph t mw (index t) true) y z) : GE t mw true y z :=
  edge_ge t mw hwf hok (succ_ge t mw h)

theorem pred_E {g : Graph} (hg : g = graph t mw (index t) true) :
    ∀ x y, y ∈ g.pred.getD x [] → E g y x := by
  intro x y h; subst hg
  unfold E graph at *
  exact mem_group.mpr (pred_ge t mw h)

/-- **Each cheap condition is a real ordering**: `quick` says "ordered" only when `verdict` does. -/
theorem quick_ordered (hwf : wfB t = true) (hok : trackedOk t (index t) = true) {O : Oracle}
    (hO : O.Ok (graph t mw (index t) true) (index t)) {a b : Op} {u : Nat}
    (h : quick t O (resBars t) (mkUse t (index t) O x (bufBars t) (texBars t) (callsBy t) a u)
      (mkUse t (index t) O x (bufBars t) (texBars t) (callsBy t) b u) u = true) :
    verdict t mw a b u = .ordered := by
  suffices hc : FwdOrd t mw (Star (GE t mw true)) a b u by
    unfold verdict verdictR
    split
    · rfl
    · rename_i hn; exact absurd (Or.inl hc) hn
  unfold quick at h
  split at h
  · rename_i he
    have he : a.enc = b.enc := beq_iff_eq.mp he
    refine Or.inl ⟨he, fun i hi => ?_⟩
    unfold intra mkUse at h
    simp only [index_enc] at h
    have hi' : t.enc a.enc = some i := by simpa using hi
    rw [hi'] at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Option.any_eq_true,
      List.any_eq_true, decide_eq_true_eq] at h
    rcases h with ((h | ⟨hc, hn⟩) | ⟨n, hn, hlt⟩) | ⟨n, hn, hlt⟩
    · exact Or.inl h
    · refine Or.inr (Or.inl ⟨hc, fun ⟨c, hm, hce, hlo, hhi⟩ => ?_⟩)
      have hm' : (c.lo, c.hi) ∈ (callsBy t).getD a.enc [] :=
        mem_group.mpr (List.mem_map.mpr ⟨c, hm, by rw [hce]⟩)
      have := List.any_eq_false.mp hn _ hm'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      exact this ⟨hlo, hhi⟩
    · obtain ⟨hn1, hn2⟩ := minAbove_spec hn
      cases ht : t.isTex u with
      | true =>
        simp only [ht, ↓reduceIte] at hn1
        obtain ⟨br, hbr, hbe, hm4, hbt, rfl⟩ := mem_texBars t hn1
        exact Or.inr (Or.inr (Or.inl ⟨br, hbr, hbe, hn2, hlt, hm4, Or.inl (by simp [Barrier.coversScope, ht, hbt])⟩))
      | false =>
        simp only [ht, Bool.false_eq_true, ↓reduceIte] at hn1
        obtain ⟨br, hbr, hbe, hm4, hbb, rfl⟩ := mem_bufBars t hn1
        exact Or.inr (Or.inr (Or.inl ⟨br, hbr, hbe, hn2, hlt, hm4, Or.inl (by simp [Barrier.coversScope, ht, hbb])⟩))
    · obtain ⟨br, hbr, hbe, hm4, hbu, rfl⟩ := mem_resBars t hn
      exact Or.inr (Or.inr (Or.inl ⟨br, hbr, hbe, hlt.1, hlt.2, hm4, Or.inr hbu⟩))
  · rename_i hne
    have hne : a.enc ≠ b.enc := by simpa [mkUse] using hne
    refine Or.inr ⟨hne, ?_⟩
    simp only [Bool.or_eq_true] at h
    rcases h with ((((h | h) | h) | h) | h)
    · -- a tracked buffer
      left
      unfold short mkUse at h
      simp only [index_cb, index_enc, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨⟨hu, hca⟩, hea⟩, hcb⟩, heb⟩, hord⟩ := h
      refine ⟨hu, by simp [isMtl4, hca, hea], by simp [isMtl4, hcb, heb], ?_⟩
      rcases hord with h | h
      · exact Or.inl h
      · split at h
        · rename_i ca cb hca' hcb'
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h
          exact Or.inr ⟨ca, by simp [hca'], cb, by simp [hcb'], h.1, h.2⟩
        · cases h
    · -- a path of edges
      right; left; left
      have hp := Oracle.reaches_plus hO h
      obtain ⟨z, hz, hzb⟩ := (Plus.bind (fun _ _ h => Plus.single (E_ge t mw hwf hok h)) hp).head_star
      exact ⟨z, target_mem t mw hz, hz, hzb⟩
    · -- through a hub
      right; left; left
      obtain ⟨i, hia, hib⟩ := List.any_eq_true.mp h
      unfold mkUse at hia hib
      simp only [List.mem_filter, List.mem_range] at hia
      simp only [List.elem_iff, List.mem_filter, List.mem_range] at hib
      cases hi : O.hubs[i]? with
      | none => rw [hi] at hia; simp at hia
      | some p =>
        rw [hi] at hia hib
        obtain ⟨r, hF, hB⟩ := hO.2.2.2.2 i p.1 p.2 hi
        have hs : Star (E (graph t mw (index t) true)) (.enc a.enc) (.enc b.enc) :=
          Star.trans (hB _ (by simpa using hia.2)) (hF _ (by simpa using hib.2))
        have hp := Star.plus hs (by simpa using hne)
        obtain ⟨z, hz, hzb⟩ := (Plus.bind (fun _ _ h => Plus.single (E_ge t mw hwf hok h)) hp).head_star
        exact ⟨z, target_mem t mw hz, hz, hzb⟩
    · -- an encoder `a`'s reaches, whose command buffer the program saw done before `b`'s commit
      right; left; right
      unfold hop mkUse at h
      simp only [index_cb] at h
      split at h
      · rename_i h0 c k hh hk
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
        obtain ⟨y, i, hy, hi, hc, hm⟩ := hO.2.2.1 _ _ hh
        rw [index_enc] at hi
        cases hcb : t.cb b.cb with
        | none => rw [hcb] at hk; cases hk
        | some cb =>
          rw [hcb] at hk
          refine ⟨y, List.mem_map.mpr ⟨(y, i), lookup_mem _ _ _ hi, rfl⟩,
            Star.mono (fun _ _ h => E_ge t mw hwf hok h) hy, i, by simp [hi], by rw [hc]; exact h.1,
            h0, index_host_sub t hwf (by rw [hc]; exact hm), Or.inl ⟨cb, by simp [hcb], k, ?_, h.2⟩⟩
          simpa using hk
      · cases h
    · -- ... or before a host step that reaches `b`
      right; left; right
      unfold hopStep2 mkUse at h
      split at h
      · rename_i h0 c s0 hh hs
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
        obtain ⟨y, i, hy, hi, hc, hm⟩ := hO.2.2.1 _ _ hh
        rw [index_enc] at hi
        have hp := Plus.bind (fun _ _ h => Plus.single (E_ge t mw hwf hok h)) (hO.2.2.2.1 _ _ hs)
        obtain ⟨z, hz, _⟩ := hp.head_star
        refine ⟨y, List.mem_map.mpr ⟨(y, i), lookup_mem _ _ _ hi, rfl⟩,
          Star.mono (fun _ _ h => E_ge t mw hwf hok h) hy, i, by simp [hi], by rw [hc]; exact h.1,
          h0, index_host_sub t hwf (by rw [hc]; exact hm),
          Or.inr ⟨s0, step_mem_steps t (source_mem t mw hz), h.2, hp.star⟩⟩
      · cases h

end QuickProof

/-! ## The enumeration -/

/-- A reported pair: `a`'s and `b`'s positions, the buffer, `verdictFast`'s answer. -/
abbrev Out := Nat × Nat × Nat × Except String Verdict

/-- The enumeration's state: the pairs, how many were found (past `cap` they are counted, not
kept), how many full verdicts were computed (past `budget`: reported undecided). -/
structure St where
  out : List Out
  n : Nat
  spent : Nat
  cache : ReachCache := .empty

/-- What the enumeration needs at every pair. -/
structure Ctx where
  t : Trace
  ix : Index              -- `index t`
  ok : Bool               -- `trust`
  rb : HashMap (Nat × Nat) (List Nat)
  O : Oracle
  gt : Graph
  gf : Graph
  cap : Nat
  budget : Nat

/-- The trusted part may be used: ids distinct (operations: the answers name them by
position), tracked groups strictly ordered. -/
def trust (t : Trace) : Bool := wfB t && trackedOk t (index t) && nodupB (t.ops.map (·.n))

def isOrdered : Except String Verdict → Bool
  | .ok .ordered => true
  | _ => false

theorem isOrdered_iff (r : Except String Verdict) : isOrdered r = true ↔ r = .ok .ordered := by
  unfold isOrdered; split <;> simp_all

def St.add (st : St) (k : Ctx) (o : Out) : St :=
  { st with out := if st.n < k.cap then o :: st.out else st.out, n := st.n + 1 }

/-- What the pair `a`, `b` of buffer `u` reports: a candidate (`a` encoded first) that `quick`
does not settle, with `verdictFast`'s answer unless it is "ordered". Without `trust`, every
candidate is reported undecided. -/
def check (k : Ctx) (a b : Use) (u : Nat) (st : St) : St :=
  if a.o.n < b.o.n && (a.w || b.w) && !(a.r && b.r) && !(a.fw && b.fw) then
    if !k.ok then st.add k (a.o.n, b.o.n, u, .error "trace not well formed")
    else if quick k.t k.O k.rb a b u then st
    else if st.spent < k.budget then
      let (r, cache') := verdictFastCached k.t k.ix k.gt k.gf st.cache a.o b.o u
      let st' := { st with cache := cache' }
      if isOrdered r then { st' with spent := st'.spent + 1 }
      else { st'.add k (a.o.n, b.o.n, u, r) with spent := st'.spent + 1 }
    else st.add k (a.o.n, b.o.n, u, .error "not decided")
  else st

def check2 (k : Ctx) (p q : Use) (u : Nat) (st : St) : St :=
  if p.o.n < q.o.n then check k p q u st else check k q p u st

def emitFor (k : Ctx) (u : Nat) (p : Use) : List Use → St → St
  | [], st => st
  | q :: qs, st => emitFor k u p qs (check2 k p q u st)

def pairsGo (k : Ctx) (u : Nat) : List Use → St → St
  | [], st => st
  | p :: rest, st => pairsGo k u rest (emitFor k u p rest st)

/-- Each operation's uses of the buffers it may access, by buffer (operations of command
buffers never committed left out). -/
def uses (t : Trace) (x : Obs) (O : Oracle) : List (Nat × Use) :=
  let ix := index t
  let bb := bufBars t
  let tb := texBars t
  let cl := callsBy t
  t.ops.flatMap fun o =>
    if (match ix.cb[o.cb]? with | some c => c.commit.isNone | none => false) then []
    else o.bufs.filterMap fun u =>
      if !x.acc o u then none else some (u, mkUse t ix O x bb tb cl o u)

/-- The encoders in creation order. -/
def encOrder (t : Trace) : List Nat :=
  ((t.encs.toArray.qsort fun p q => p.2.n < q.2.n).toList).map (·.1)

/-- The context of trace `t`. -/
def ctx (t : Trace) (mw : Op → Nat → Bool) (cap budget : Nat) : Ctx :=
  let ix := index t
  let gt := graph t mw ix true
  { t := t, ix := ix, ok := trust t, rb := resBars t, O := oracle gt ix (encOrder t), gt := gt,
    gf := graph t mw ix false, cap := cap, budget := budget }

/-- The pairs of context `k`. -/
def pairsWith (k : Ctx) (x : Obs) : St :=
  (group (uses k.t x k.O)).toList.foldl (fun st p => pairsGo k p.1 p.2 st) ⟨[], 0, 0, .empty⟩

/-- **The reported pairs** (`St.n > cap`: some were counted, not kept). -/
def pairs (t : Trace) (mw : Op → Nat → Bool) (x : Obs) (cap budget : Nat) : St :=
  pairsWith (ctx t mw cap budget) x

/-! ## Completeness -/

section Complete
variable (k : Ctx)

/-- The pairs and counts only grow. -/
def Grows (st st' : St) : Prop := (∀ o ∈ st.out, o ∈ st'.out) ∧ st.n ≤ st'.n

theorem grows_refl (st : St) : Grows st st := ⟨fun _ h => h, Nat.le_refl _⟩

theorem grows_trans {a b c : St} (h1 : Grows a b) (h2 : Grows b c) : Grows a c :=
  ⟨fun o h => h2.1 o (h1.1 o h), Nat.le_trans h1.2 h2.2⟩

theorem add_grows (st : St) (o : Out) : Grows st (st.add k o) := by
  refine ⟨fun o' h => ?_, by simp [St.add]⟩
  unfold St.add; dsimp only; split
  · exact List.mem_cons_of_mem _ h
  · exact h

theorem check_cache_ok (a b : Use) (u : Nat) (st : St) (hc : st.cache.Ok k.gt k.gf) :
    (check k a b u st).cache.Ok k.gt k.gf := by
  unfold check
  split
  · split
    · exact hc
    · split
      · exact hc
      · split
        · have hvc := (verdictFastCached_eq k.t k.ix k.gt k.gf hc a.o b.o u).2
          dsimp only
          split <;> exact hvc
        · exact hc
  · exact hc

theorem check2_cache_ok (p q : Use) (u : Nat) (st : St) (hc : st.cache.Ok k.gt k.gf) :
    (check2 k p q u st).cache.Ok k.gt k.gf := by
  unfold check2; split <;> exact check_cache_ok k _ _ u st hc

theorem emitFor_cache_ok (u : Nat) (p : Use) : ∀ (qs : List Use) (st : St),
    st.cache.Ok k.gt k.gf → (emitFor k u p qs st).cache.Ok k.gt k.gf
  | [], _, hc => hc
  | q :: qs, st, hc => emitFor_cache_ok u p qs _ (check2_cache_ok k p q u st hc)

theorem pairsGo_cache_ok (u : Nat) : ∀ (l : List Use) (st : St),
    st.cache.Ok k.gt k.gf → (pairsGo k u l st).cache.Ok k.gt k.gf
  | [], _, hc => hc
  | p :: rest, st, hc => pairsGo_cache_ok u rest _ (emitFor_cache_ok k u p rest st hc)

theorem check_grows (a b : Use) (u : Nat) (st : St) : Grows st (check k a b u st) := by
  unfold check
  split
  · split
    · exact add_grows k _ _
    · split
      · exact grows_refl _
      · split
        · dsimp only
          split
          · exact ⟨fun o h => h, Nat.le_refl _⟩
          · exact add_grows k { st with cache := (verdictFastCached k.t k.ix k.gt k.gf st.cache a.o b.o u).2 } _
        · exact add_grows k _ _
  · exact grows_refl _

theorem check2_grows (p q : Use) (u : Nat) (st : St) : Grows st (check2 k p q u st) := by
  unfold check2; split <;> exact check_grows k _ _ u st

theorem emitFor_grows (u : Nat) (p : Use) : ∀ (qs : List Use) (st : St), Grows st (emitFor k u p qs st)
  | [], st => grows_refl st
  | q :: qs, st => grows_trans (check2_grows k p q u st) (emitFor_grows u p qs _)

theorem pairsGo_grows (u : Nat) : ∀ (l : List Use) (st : St), Grows st (pairsGo k u l st)
  | [], st => grows_refl st
  | p :: rest, st => grows_trans (emitFor_grows k u p rest st) (pairsGo_grows u rest _)

theorem fold_grows : ∀ (gs : List (Nat × List Use)) (st : St),
    Grows st (gs.foldl (fun st p => pairsGo k p.1 p.2 st) st)
  | [], st => grows_refl st
  | _ :: gs, _ => grows_trans (pairsGo_grows k _ _ _) (fold_grows gs _)

/-- The pair `a`, `b` on buffer `u` was reported as not ordered, or the output was cut. -/
def Sees (a b u : Nat) (st : St) : Prop :=
  (∃ r, r ≠ .ok .ordered ∧ (a, b, u, r) ∈ st.out) ∨ k.cap ≤ st.n

theorem sees_grows {a b u : Nat} {st st' : St} (h : Sees k a b u st) (hg : Grows st st') :
    Sees k a b u st' := by
  rcases h with ⟨r, hr, h⟩ | h
  · exact Or.inl ⟨r, hr, hg.1 _ h⟩
  · exact Or.inr (Nat.le_trans h hg.2)

theorem add_sees {a b u : Nat} {r : Except String Verdict} (hr : r ≠ .ok .ordered) (st : St) :
    Sees k a b u (st.add k (a, b, u, r)) := by
  unfold St.add Sees
  dsimp only
  split
  · exact Or.inl ⟨r, hr, List.mem_cons_self⟩
  · exact Or.inr (by omega)

theorem emitFor_sees (u : Nat) (p q : Use) {a b : Nat}
    (hq : ∀ st, st.cache.Ok k.gt k.gf → Sees k a b u (check2 k p q u st)) :
    ∀ (qs : List Use) (st : St), st.cache.Ok k.gt k.gf → q ∈ qs → Sees k a b u (emitFor k u p qs st)
  | [], _, _, h => absurd h List.not_mem_nil
  | q' :: qs, st, hc, h => by
    unfold emitFor
    rcases List.mem_cons.mp h with rfl | h
    · exact sees_grows k (hq st hc) (emitFor_grows k u p qs _)
    · exact emitFor_sees u p q hq qs _ (check2_cache_ok k p q' u st hc) h

/-- Every pair of members of the list is checked, in the right order. -/
theorem pairsGo_sees (u : Nat) {a b : Use} (hab : a.o.n < b.o.n)
    (hr : ∀ st, st.cache.Ok k.gt k.gf → Sees k a.o.n b.o.n u (check k a b u st)) :
    ∀ (l : List Use) (st : St), st.cache.Ok k.gt k.gf → a ∈ l → b ∈ l → Sees k a.o.n b.o.n u (pairsGo k u l st)
  | [], _, _, ha, _ => absurd ha List.not_mem_nil
  | p :: rest, st, hc, ha, hb => by
    unfold pairsGo
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · omega
    · refine sees_grows k (emitFor_sees k u a b (fun st hst => ?_) rest st hc hb') (pairsGo_grows k u rest _)
      unfold check2; rw [ite_eq_left hab]; exact hr st hst
    · refine sees_grows k (emitFor_sees k u b a (fun st hst => ?_) rest st hc ha') (pairsGo_grows k u rest _)
      unfold check2; rw [ite_eq_right (by omega)]; exact hr st hst
    · exact pairsGo_sees u hab hr rest _ (emitFor_cache_ok k u p rest st hc) ha' hb'

theorem fold_sees {a b u : Nat} {l : List Use}
    (h : ∀ st, st.cache.Ok k.gt k.gf → Sees k a b u (pairsGo k u l st)) :
    ∀ (gs : List (Nat × List Use)) (st : St), st.cache.Ok k.gt k.gf → (u, l) ∈ gs →
      Sees k a b u (gs.foldl (fun st p => pairsGo k p.1 p.2 st) st)
  | [], _, _, hm => absurd hm List.not_mem_nil
  | g :: gs, st, hc, hm => by
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hm with rfl | hm
    · exact sees_grows k (h st hc) (fold_grows k gs _)
    · exact fold_sees h gs _ (pairsGo_cache_ok k g.1 g.2 st hc) hm

end Complete

section Main
variable (t : Trace) (mw : Op → Nat → Bool) (x : Obs) (cap budget : Nat)

theorem ctx_ok : (oracle (graph t mw (index t) true) (index t) (encOrder t)).Ok
    (graph t mw (index t) true) (index t) :=
  oracle_ok _ _ _ (pred_E t mw rfl)

/-- A candidate is reported by `check`, unless `verdict` orders it. -/
theorem check_sees {a b : Op} {u : Nat} (hc : Cand t x a b u) (hv : verdict t mw a b u ≠ .ordered)
    (st : St) (hcache : st.cache.Ok (ctx t mw cap budget).gt (ctx t mw cap budget).gf) :
    Sees (ctx t mw cap budget) a.n b.n u (check (ctx t mw cap budget)
      (mkUse t (index t) (ctx t mw cap budget).O x (bufBars t) (texBars t) (callsBy t) a u)
      (mkUse t (index t) (ctx t mw cap budget).O x (bufBars t) (texBars t) (callsBy t) b u) u st) := by
  obtain ⟨_, _, hab, _, _, _, _, _, _, hw, hr, hfw⟩ := hc
  unfold check
  rw [ite_eq_left]
  rotate_left
  · simp only [mkUse, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff]
    refine ⟨⟨⟨decide_eq_true hab, hw⟩, ?_⟩, ?_⟩
    · cases h1 : x.r a u <;> cases h2 : x.r b u <;> simp_all
    by_cases h1 : x.fword[a.n]? = some u
    · right; simp only [beq_eq_false_iff_ne, ne_eq]; exact fun h2 => hfw ⟨h1, h2⟩
    · left; simpa using h1
  split
  · exact add_sees _ (by simp) st
  · rename_i htr
    have htr : trust t = true := by simpa [ctx] using htr
    have hwf : wfB t = true := by unfold trust at htr; simp only [Bool.and_eq_true] at htr; exact htr.1.1
    have hok : trackedOk t (index t) = true := by
      unfold trust at htr; simp only [Bool.and_eq_true] at htr; exact htr.1.2
    split
    · rename_i hq
      exact absurd (quick_ordered t mw x hwf hok (ctx_ok t mw) hq) hv
    · split
      · dsimp only
        have hveq := (verdictFastCached_eq t (index t) (graph t mw (index t) true)
          (graph t mw (index t) false) hcache a b u).1
        split
        · rename_i hf
          dsimp only [ctx, mkUse] at hf
          rw [hveq] at hf
          exact absurd (verdictFast_ordered t mw hwf hok ((isOrdered_iff _).mp hf)) hv
        · rename_i hf
          refine sees_grows _ (add_sees _ (fun h => hf ((isOrdered_iff _).mpr h))
            { st with cache := (verdictFastCached t (index t) (ctx t mw cap budget).gt
              (ctx t mw cap budget).gf st.cache a b u).2 })
            ⟨fun _ h => h, Nat.le_refl _⟩
      · exact add_sees _ (by simp) st

/-- **Every candidate pair that `verdict` does not order is reported**, unless more than `cap`
pairs were found (the executable says so). -/
theorem pairs_complete {a b : Op} {u : Nat} (hc : Cand t x a b u) (hv : verdict t mw a b u ≠ .ordered) :
    (∃ r, r ≠ .ok .ordered ∧ (a.n, b.n, u, r) ∈ (pairs t mw x cap budget).out) ∨
      cap ≤ (pairs t mw x cap budget).n := by
  have huse : ∀ o, o ∈ t.ops → ¬ Dead t o → u ∈ o.bufs → x.acc o u = true →
      (u, mkUse t (index t) (ctx t mw cap budget).O x (bufBars t) (texBars t) (callsBy t) o u) ∈ uses t x (ctx t mw cap budget).O := by
    intro o ho hd hu hm
    unfold uses
    refine List.mem_flatMap.mpr ⟨o, ho, ?_⟩
    rw [ite_eq_right]
    · refine List.mem_filterMap.mpr ⟨u, hu, ?_⟩
      rw [ite_eq_right (by simpa using hm)]
    · rw [index_cb]
      intro h
      split at h
      · rename_i c hc
        exact hd ⟨c, by simp [hc], by simpa using h⟩
      · cases h
  have hc' := hc
  obtain ⟨ha, hb, hab, hua, hub, hda, hdb, hma, hmb, _, _, _⟩ := hc'
  let L := uses t x (ctx t mw cap budget).O
  have hA := mem_group.mpr (huse a ha hda hua hma)
  have hB := mem_group.mpr (huse b hb hdb hub hmb)
  have hsome : (group L)[u]? = some ((group L).getD u []) := by
    rw [HashMap.getD_eq_getD_getElem?] at hA ⊢
    cases h : (group L)[u]? with
    | none => rw [h] at hA; simp at hA
    | some l => rfl
  have hP : ∀ st, st.cache.Ok (ctx t mw cap budget).gt (ctx t mw cap budget).gf →
      Sees (ctx t mw cap budget) a.n b.n u
      (pairsGo (ctx t mw cap budget) u ((group L).getD u []) st) := fun st hst =>
    pairsGo_sees _ u (a := mkUse t (index t) (ctx t mw cap budget).O x (bufBars t) (texBars t) (callsBy t) a u)
      (b := mkUse t (index t) (ctx t mw cap budget).O x (bufBars t) (texBars t) (callsBy t) b u) hab
      (fun st hst => check_sees t mw x cap budget hc hv st hst) _ st hst hA hB
  exact fold_sees _ hP _ _ (ReachCache.empty_ok _ _) (HashMap.mem_toList_iff_getElem?_eq_some.mpr hsome)

end Main

/-! ## The host-race fence-word skip -/

/-- `host.check_host_races`: a CPU access to the fence word of an MLX fence kernel is the
synchronisation itself, never a host race; any other trap is `HazardRules.hostTier`'s. -/
def hostTierW (t : Trace) (cx : HazardRules.Ctx) (x : Obs) (uid : Nat) (tr : HazardRules.Trap) :
    HazardRules.Tier :=
  if x.fword[tr.op.n]? = some uid then .none else HazardRules.hostTier t cx tr

theorem hostTierW_fence {t : Trace} {cx : HazardRules.Ctx} {x : Obs} {uid : Nat}
    {tr : HazardRules.Trap} (h : x.fword[tr.op.n]? = some uid) : hostTierW t cx x uid tr = .none := by
  simp [hostTierW, h]

theorem hostTierW_other {t : Trace} {cx : HazardRules.Ctx} {x : Obs} {uid : Nat}
    {tr : HazardRules.Trap} (h : x.fword[tr.op.n]? ≠ some uid) :
    hostTierW t cx x uid tr = HazardRules.hostTier t cx tr := by
  simp [hostTierW, h]

end AIRLean.HazardPairs
