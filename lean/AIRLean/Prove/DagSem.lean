import AIRLean.Prove.Dag
import AIRLean.Prove.Rewrite
import AIRLean.Symb.Simp
import AIRLean.Prove.ProofUtil

/-!
# The meaning of prove mode's DAG

`Dag.Cons d V m0 mf`: the node values `V` are those of the DAG `d` when the bytes before the
launch are `m0` and after it `mf`: a non-`var` node has its operation's value (`Node.sem`), an
input node the byte of `m0`, an output node the byte of `mf`, an opaque node its operation's
value (`Opq.evalA`). `Dag.Sub d d'`: `d'` extends `d` (the nodes and what the `var` nodes stand
for are kept), so `Cons d'` gives `Cons d`. Every smart constructor extends the DAG and gives an
operand whose value is the operation's (`node_val`, `bin_val`, ...); operands are read at a
width (`Arg.val`), so no typing of the DAG is needed. `Dag.evalV` gives the values for given
memories, `Cons` when the DAG passes `Dag.wfB` (`evalV_cons`).
-/

namespace AIRLean.Prove
open AIRLean.Symb
open AIRLean.Sem.Group (Loc)

/-- A 1-bit operand that is true under `V`. -/
def holds (V : Nat → PBV) (c : Arg) : Prop := (c.val V 1).getLsbD 0 = true

/-- `d'` extends `d`. -/
def Dag.Sub (d d' : Dag) : Prop :=
  d.nodes.size ≤ d'.nodes.size ∧ ∀ k, k < d.nodes.size →
    d'.nodes[k]? = d.nodes[k]? ∧ d'.inputs.get? k = d.inputs.get? k ∧
    d'.outputs.get? k = d.outputs.get? k ∧ d'.opq.get? k = d.opq.get? k

/-- `V` gives the nodes of `d` their values for memories `m0` (before) and `mf` (after). -/
def Dag.Cons (d : Dag) (V : Nat → PBV) (m0 mf : Loc → UInt8) : Prop :=
  ∀ k (h : k < d.nodes.size),
    (V k).w = d.nodes[k].w ∧
    (d.nodes[k].op ≠ .var → V k = ⟨d.nodes[k].sem k (fun _ => 0) V⟩) ∧
    (∀ l, d.inputs.get? k = some l → (V k).bv.toNat = (m0 l).toNat) ∧
    (∀ l, d.outputs.get? k = some l → (V k).bv.toNat = (mf l).toNat) ∧
    (∀ o, d.opq.get? k = some o →
      (V k).bv.toNat = (o.evalA V d.nodes[k].a d.nodes[k].b d.nodes[k].c).toNat % 2 ^ o.width)

/-- The node values for memories `m0`, `mf` (`Launch.Dag.evalC` with outputs). -/
def Dag.evalArr (d : Dag) (m0 mf : Loc → UInt8) : Array PBV :=
  (List.range d.nodes.size).foldl (fun vals k =>
    let n := d.nodes[k]!
    let get := getA vals
    vals.push <| match n.op with
      | .var =>
        match d.inputs.get? k, d.outputs.get? k, d.opq.get? k with
        | some l, _, _ => ⟨BitVec.ofNat n.w (m0 l).toNat⟩
        | none, some l, _ => ⟨BitVec.ofNat n.w (mf l).toNat⟩
        | none, none, some o => ⟨BitVec.ofNat n.w (o.evalA get n.a n.b n.c).toNat⟩
        | none, none, none => ⟨BitVec.ofNat n.w 0⟩
      | _ => ⟨n.sem k (fun _ => 0) get⟩) #[]

def Dag.evalV (d : Dag) (m0 mf : Loc → UInt8) : Nat → PBV := getA (d.evalArr m0 mf)

-- The derived `==` of opaque operations is equality (the opaque-node cache check).
deriving instance ReflBEq, LawfulBEq for AIRLean.IR.FKind
deriving instance ReflBEq, LawfulBEq for AIRLean.IR.FCmp
deriving instance ReflBEq, LawfulBEq for AIRLean.Sem.Float.FBin
deriving instance ReflBEq, LawfulBEq for AIRLean.Sem.Float.RMode
deriving instance ReflBEq, LawfulBEq for Opq

section
variable {d d' d'' : Dag} {V : Nat → PBV} {m0 mf : Loc → UInt8}

theorem Dag.Sub.refl (d : Dag) : d.Sub d := ⟨Nat.le_refl _, fun _ _ => ⟨rfl, rfl, rfl, rfl⟩⟩

theorem Dag.Sub.trans (h1 : d.Sub d') (h2 : d'.Sub d'') : d.Sub d'' := by
  refine ⟨Nat.le_trans h1.1 h2.1, fun k hk => ?_⟩
  obtain ⟨a1, b1, c1, e1⟩ := h1.2 k hk
  obtain ⟨a2, b2, c2, e2⟩ := h2.2 k (Nat.lt_of_lt_of_le hk h1.1)
  exact ⟨a2.trans a1, b2.trans b1, c2.trans c1, e2.trans e1⟩

theorem Dag.Sub.getElem (h : d.Sub d') {k : Nat} (hk : k < d.nodes.size) :
    d'.nodes[k]'(Nat.lt_of_lt_of_le hk h.1) = d.nodes[k] := by
  have := (h.2 k hk).1
  rw [Array.getElem?_eq_getElem (Nat.lt_of_lt_of_le hk h.1), Array.getElem?_eq_getElem hk] at this
  exact Option.some.inj this

theorem Dag.Cons.mono (h : d.Sub d') (hc : d'.Cons V m0 mf) : d.Cons V m0 mf := by
  intro k hk
  obtain ⟨hi, ho, hq⟩ := (h.2 k hk).2
  have hn := h.getElem hk
  obtain ⟨c1, c2, c3, c4, c5⟩ := hc k (Nat.lt_of_lt_of_le hk h.1)
  rw [hn] at c1 c2 c5
  exact ⟨c1, c2, fun l hl => c3 l (hi ▸ hl), fun l hl => c4 l (ho ▸ hl), fun o ho' => c5 o (hq ▸ ho')⟩

/-! ## The values of the nodes -/

/-- The value `evalArr` gives node `k`, which is `n`, from the values `get` of the earlier nodes. -/
def Dag.valN (d : Dag) (m0 mf : Loc → UInt8) (get : Nat → PBV) (k : Nat) (n : Node) : PBV :=
  match n.op with
  | .var =>
    match d.inputs.get? k, d.outputs.get? k, d.opq.get? k with
    | some l, _, _ => ⟨BitVec.ofNat n.w (m0 l).toNat⟩
    | none, some l, _ => ⟨BitVec.ofNat n.w (mf l).toNat⟩
    | none, none, some o => ⟨BitVec.ofNat n.w (o.evalA get n.a n.b n.c).toNat⟩
    | none, none, none => ⟨BitVec.ofNat n.w 0⟩
  | _ => ⟨n.sem k (fun _ => 0) get⟩

def Dag.valAt (d : Dag) (m0 mf : Loc → UInt8) (get : Nat → PBV) (k : Nat) : PBV :=
  d.valN m0 mf get k d.nodes[k]!

/-- The first `n` values of a table filled in order by `F`. -/
def preVals (F : (Nat → PBV) → Nat → PBV) (n : Nat) : Array PBV :=
  (List.range n).foldl (fun vals k => vals.push (F (getA vals) k)) #[]

theorem evalArr_eq : d.evalArr m0 mf = preVals (d.valAt m0 mf) d.nodes.size := rfl

theorem preVals_succ (F : (Nat → PBV) → Nat → PBV) (n : Nat) :
    preVals F (n + 1) = (preVals F n).push (F (getA (preVals F n)) n) := by
  simp only [preVals, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem preVals_size (F : (Nat → PBV) → Nat → PBV) (n : Nat) : (preVals F n).size = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [preVals_succ, Array.size_push, ih]

theorem preVals_getA_le (F : (Nat → PBV) → Nat → PBV) {k n m : Nat} (hk : k < n) (hnm : n ≤ m) :
    getA (preVals F m) k = getA (preVals F n) k := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.lt_or_ge n (m + 1) with h | h
    · rw [preVals_succ, getA, getD_push_lt (by rw [preVals_size]; omega)]
      exact ih (by omega)
    · rw [show n = m + 1 by omega]

theorem preVals_getA (F : (Nat → PBV) → Nat → PBV) {k n : Nat} (hk : k < n) :
    getA (preVals F n) k = F (getA (preVals F k)) k := by
  rw [preVals_getA_le F (Nat.lt_succ_self k) (by omega : k + 1 ≤ n), preVals_succ, getA,
    getD_push_eq (preVals_size F k)]

theorem preVals_getA_ge (F : (Nat → PBV) → Nat → PBV) {k n : Nat} (hk : n ≤ k) :
    getA (preVals F n) k = ⟨0#0⟩ := by
  simp only [getA, Array.getD_eq_getD_getElem?]
  rw [Array.getElem?_eq_none (by rw [preVals_size]; omega)]; rfl

theorem preVals_congr {F G : (Nat → PBV) → Nat → PBV} {n : Nat}
    (h : ∀ get k, k < n → F get k = G get k) : preVals F n = preVals G n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [preVals_succ, preVals_succ, ih (fun get k hk => h get k (by omega)), h _ _ (by omega)]

/-- The local conditions `wfB` gives node `k`. -/
theorem Dag.wfB_at (hw : d.wfB = true) {k : Nat} (hk : k < d.nodes.size) :
    d.nodes[k].a.before k = true ∧ d.nodes[k].b.before k = true ∧
    d.nodes[k].c.before k = true ∧
    (match d.inputs.get? k, d.outputs.get? k, d.opq.get? k with
      | some _, none, none | none, some _, none => d.nodes[k].op == .var && d.nodes[k].w == 8
      | none, none, some o => d.nodes[k].op == .var && d.nodes[k].w == o.width
      | none, none, none => true
      | _, _, _ => false) = true := by
  simp only [Dag.wfB, List.all_eq_true, List.mem_range] at hw
  have := hw k hk
  simp only [getElem!_pos d.nodes k hk, Bool.and_eq_true] at this
  exact ⟨this.1.1.1.1, this.1.1.1.2, this.1.1.2, this.2⟩

theorem Node.sem_congr (n : Node) {k : Nat} (ha : n.a.before k = true) (hb : n.b.before k = true)
    (hc : n.c.before k = true) (env : Nat → Nat) {get get' : Nat → PBV}
    (h : ∀ j, j < k → get j = get' j) : n.sem k env get = n.sem k env get' := by
  have hx : ∀ x : Arg, x.before k = true → ∀ w, x.val get w = x.val get' w := fun x hx w =>
    Arg.val_congr x w fun j hj => by subst hj; exact h j (by simpa [Arg.before] using hx)
  obtain ⟨op, w, aw, a, b, c⟩ := n
  simp only [Node.sem, hx a ha, hx b hb, hx c hc]

theorem Dag.valN_congr {k : Nat} {n : Node} (ha : n.a.before k = true)
    (hb : n.b.before k = true) (hc : n.c.before k = true) {get get' : Nat → PBV}
    (h : ∀ j, j < k → get j = get' j) : d.valN m0 mf get k n = d.valN m0 mf get' k n := by
  have hx : ∀ x : Arg, x.before k = true → ∀ w, x.val get w = x.val get' w := fun x hx w =>
    Arg.val_congr x w fun j hj => by subst hj; exact h j (by simpa [Arg.before] using hx)
  unfold Dag.valN
  split
  · simp only [Opq.evalA, hx _ ha, hx _ hb, hx _ hc]
  · rw [Node.sem_congr _ ha hb hc _ h]

theorem Dag.valAt_congr (hw : d.wfB = true) {k : Nat} (hk : k < d.nodes.size) {get get' : Nat → PBV}
    (h : ∀ j, j < k → get j = get' j) : d.valAt m0 mf get k = d.valAt m0 mf get' k := by
  obtain ⟨ha, hb, hc, -⟩ := d.wfB_at hw hk
  simp only [Dag.valAt]
  rw [getElem!_pos d.nodes k hk]
  exact Dag.valN_congr ha hb hc h

theorem evalV_eq (hw : d.wfB = true) {k : Nat} (hk : k < d.nodes.size) :
    d.evalV m0 mf k = d.valN m0 mf (d.evalV m0 mf) k d.nodes[k] := by
  simp only [Dag.evalV, evalArr_eq]
  rw [preVals_getA _ hk, ← getElem!_pos d.nodes k hk]
  exact Dag.valAt_congr hw hk fun j hj => (preVals_getA_le _ hj (by omega)).symm

theorem Dag.valN_w (get : Nat → PBV) (k : Nat) (n : Node) : (d.valN m0 mf get k n).w = n.w := by
  unfold Dag.valN; split <;> (try split) <;> rfl

private theorem uint8_toNat_mod (x : UInt8) : x.toNat % 2 ^ 8 = x.toNat :=
  Nat.mod_eq_of_lt x.toNat_lt

/-- The values `evalV` gives are consistent. -/
theorem evalV_cons (hw : d.wfB = true) : d.Cons (d.evalV m0 mf) m0 mf := by
  intro k hk
  have he := evalV_eq (m0 := m0) (mf := mf) hw hk
  obtain ⟨-, -, -, hm⟩ := d.wfB_at hw hk
  generalize d.evalV m0 mf = V at he ⊢
  generalize d.nodes[k] = n at he hm ⊢
  refine ⟨by rw [he, Dag.valN_w], fun hv => by rw [he]; unfold Dag.valN; split <;> first | contradiction | rfl,
    fun l hl => ?_, fun l hl => ?_, fun o ho => ?_⟩
  · revert hm; rw [hl]; rcases ho : d.outputs.get? k with _ | l' <;> rcases hq : d.opq.get? k with _ | o <;>
      intro hm <;> simp at hm
    have hV : V k = ⟨BitVec.ofNat n.w (m0 l).toNat⟩ := by rw [he]; unfold Dag.valN; simp only [hm.1, hl]
    rw [hV]; simp only [BitVec.toNat_ofNat, hm.2, uint8_toNat_mod]
  · revert hm; rw [hl]; rcases hi : d.inputs.get? k with _ | l' <;> rcases hq : d.opq.get? k with _ | o <;>
      intro hm <;> simp at hm
    have hV : V k = ⟨BitVec.ofNat n.w (mf l).toNat⟩ := by rw [he]; unfold Dag.valN; simp only [hm.1, hi, hl]
    rw [hV]; simp only [BitVec.toNat_ofNat, hm.2, uint8_toNat_mod]
  · revert hm; rw [ho]; rcases hi : d.inputs.get? k with _ | l' <;> rcases ho' : d.outputs.get? k with _ | l <;>
      intro hm <;> simp at hm
    have hV : V k = ⟨BitVec.ofNat n.w (o.evalA V n.a n.b n.c).toNat⟩ := by rw [he]; unfold Dag.valN; simp only [hm.1, hi, ho', ho]
    rw [hV]; simp only [BitVec.toNat_ofNat, hm.2]

/-- Extending the DAG keeps the values of the old nodes (`hw` is not needed). -/
theorem evalV_sub (h : d.Sub d') (hw : d'.wfB = true) {k : Nat} (hk : k < d.nodes.size) :
    d'.evalV m0 mf k = d.evalV m0 mf k := by
  simp only [Dag.evalV, evalArr_eq]
  rw [preVals_getA_le _ hk h.1, preVals_congr (G := d.valAt m0 mf) (n := d.nodes.size)]
  intro get j hj
  obtain ⟨hi, ho, hq⟩ := (h.2 j hj).2
  have hn : d'.nodes[j]! = d.nodes[j]! := by
    rw [getElem!_pos d'.nodes j (by have := h.1; omega), getElem!_pos d.nodes j hj, h.getElem hj]
  simp only [Dag.valAt, hn]; unfold Dag.valN; simp only [hi, ho, hq]

/-- Without output nodes below `n`, the values below `n` do not depend on the bytes after (`hw`
is not needed). -/
theorem evalV_noOut (hw : d.wfB = true) {n : Nat} (ho : ∀ k l, d.outputs.get? k = some l → n ≤ k)
    {k : Nat} (hk : k < n) (mf' : Loc → UInt8) : d.evalV m0 mf k = d.evalV m0 mf' k := by
  simp only [Dag.evalV, evalArr_eq]
  rcases Nat.lt_or_ge k d.nodes.size with hs | hs
  · have hm : k < min n d.nodes.size := by omega
    rw [preVals_getA_le _ hm (Nat.min_le_right _ _), preVals_getA_le _ hm (Nat.min_le_right _ _),
      preVals_congr (G := d.valAt m0 mf') (n := min n d.nodes.size)]
    intro get j hj
    have hj' : d.outputs.get? j = none := by
      cases hq : d.outputs.get? j with
      | none => rfl
      | some l => have := ho j l hq; omega
    simp only [Dag.valAt]; unfold Dag.valN; simp only [hj']
    cases d.inputs.get? j <;> cases d.opq.get? j <;> rfl
  · rw [preVals_getA_ge _ hs, preVals_getA_ge _ hs]

/-! ## Smart constructors -/

private theorem get?_insert_ne {β : Type} (m : Std.HashMap Nat β) {i k : Nat} {v : β} (h : k ≠ i) :
    (m.insert i v).get? k = m.get? k := by
  simp [Std.HashMap.getElem?_insert, Ne.symm h]

/-- A DAG with one more node, and map entries added only at its number, extends the DAG. -/
theorem Dag.sub_push {x : Node} (hn : d'.nodes = d.nodes.push x)
    (hi : ∀ k, k < d.nodes.size → d'.inputs.get? k = d.inputs.get? k)
    (ho : ∀ k, k < d.nodes.size → d'.outputs.get? k = d.outputs.get? k)
    (hq : ∀ k, k < d.nodes.size → d'.opq.get? k = d.opq.get? k) : d.Sub d' := by
  refine ⟨by rw [hn, Array.size_push]; omega, fun k hk => ⟨?_, hi k hk, ho k hk, hq k hk⟩⟩
  rw [hn, Array.getElem?_push_lt hk, Array.getElem?_eq_getElem hk]

/-- What `Cons` says of a node found in the DAG. -/
theorem Dag.Cons.at (hc : d.Cons V m0 mf) {i : Nat} {n : Node} (hn : d.nodes[i]? = some n) :
    (V i).w = n.w ∧ (n.op ≠ .var → V i = ⟨n.sem i (fun _ => 0) V⟩) ∧
    (∀ l, d.inputs.get? i = some l → (V i).bv.toNat = (m0 l).toNat) ∧
    (∀ l, d.outputs.get? i = some l → (V i).bv.toNat = (mf l).toNat) ∧
    (∀ o, d.opq.get? i = some o →
      (V i).bv.toNat = (o.evalA V n.a n.b n.c).toNat % 2 ^ o.width) := by
  obtain ⟨hi, hn⟩ := Array.getElem_of_getElem? hn
  have := hc i hi
  rw [hn] at this
  exact this

/-- The operand of a non-`var` node of the DAG has the node's value. -/
theorem Dag.Cons.val_node (hc : d.Cons V m0 mf) {i : Nat} {n : Node} (hn : d.nodes[i]? = some n)
    (hv : n.op ≠ .var) : (Arg.node i).val V n.w = n.sem 0 (fun _ => 0) V := by
  obtain ⟨-, h2, -⟩ := hc.at hn
  simp only [Arg.val]
  rw [h2 hv]; dsimp only; rw [BitVec.setWidth_eq]
  exact Node.sem_index n hv i 0 (fun _ => 0) V

theorem Dag.Cons.toNat_node (hc : d.Cons V m0 mf) {i : Nat} {n : Node} (hn : d.nodes[i]? = some n)
    {w : Nat} (hw : n.w = w) : ((Arg.node i).val V w).toNat = (V i).bv.toNat := by
  obtain ⟨h1, -⟩ := hc.at hn
  simp only [Arg.val, BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (by rw [← hw, ← h1]; exact (V i).bv.isLt)

/-- A node with only immediate operands has the same value whatever the other values. -/
theorem allImm_sem {n : Node} (h : allImm n = true) (k : Nat) (env : Nat → Nat)
    (get get' : Nat → PBV) : n.sem k env get = n.sem k env get' := by
  obtain ⟨op, w, aw, a, b, c⟩ := n
  cases op <;> cases a <;> cases b <;> cases c <;>
    simp_all [allImm, immOf, Node.sem, Arg.val]

theorem push_val {n : Node} {r : Arg} (hn : n.op ≠ .var) (h : Dag.node.push d n = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf → r.val V n.w = n.sem 0 (fun _ => 0) V := by
  simp only [Dag.node.push, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨Dag.sub_push rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl),
    fun V m0 mf hc => hc.val_node ?_ hn⟩
  simp only [Array.getElem?_push_size]

theorem node_val {n : Node} {r : Arg} (hn : n.op ≠ .var) (h : d.node n = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf → r.val V n.w = n.sem 0 (fun _ => 0) V := by
  unfold Dag.node at h
  split at h
  · rename_i himm
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨Dag.Sub.refl d, fun V _ _ _ => ?_⟩
    simp only [Arg.val, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact allImm_sem himm _ _ _ _
  · split at h
    · split at h
      · rename_i heq
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨Dag.Sub.refl d, fun V _ _ hc => hc.val_node (by simpa using heq) hn⟩
      · exact push_val hn h
    · exact push_val hn h

theorem un_val {op : Op} {w : Nat} {a r : Arg} (hn : op ≠ .var) (h : d.un op w a = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf →
      r.val V w = ({ op, w, a } : Node).sem 0 (fun _ => 0) V := node_val hn h

theorem cmp_val {op : Op} {aw : Nat} {a b r : Arg} (hn : op ≠ .var) (h : d.cmp op aw a b = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf →
      r.val V 1 = ({ op, w := 1, aw, a, b } : Node).sem 0 (fun _ => 0) V := node_val hn h

theorem zext_val {aw w : Nat} {a r : Arg} (h : d.zext aw w a = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf → r.val V w = (a.val V aw).setWidth w := by
  unfold Dag.zext at h
  split at h
  · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    subst aw
    exact ⟨Dag.Sub.refl _, fun V _ _ _ => (BitVec.setWidth_eq _).symm⟩
  · exact node_val (by simp) h

theorem sext_val {aw w : Nat} {a r : Arg} (h : d.sext aw w a = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf → r.val V w = (a.val V aw).signExtend w := by
  unfold Dag.sext at h
  split at h
  · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    subst aw
    exact ⟨Dag.Sub.refl _, fun V _ _ _ => (BitVec.signExtend_eq _).symm⟩
  · exact node_val (by simp) h

theorem ite_val {w : Nat} {c a b r : Arg} (h : d.ite w c a b = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf →
      r.val V w = bif (c.val V 1).getLsbD 0 then a.val V w else b.val V w := by
  unfold Dag.ite at h
  split at h
  · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    refine ⟨Dag.Sub.refl _, fun V _ _ _ => ?_⟩
    simp only [Arg.val_imm, getLsbD_ofNat_one]
    split <;> simp_all
  · split at h
    · rename_i hab
      simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      simp only [beq_iff_eq] at hab; subst hab
      exact ⟨Dag.Sub.refl _, fun V _ _ _ => by cases (c.val V 1).getLsbD 0 <;> rfl⟩
    · exact node_val (by simp) h

/-! ### Extracts -/

private theorem ex_zext0 {naw nw lo w : Nat} (y : BitVec naw) (h : naw ≤ lo) :
    (y.setWidth nw).extractLsb' lo w = BitVec.ofNat w 0 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_of_ge y (lo + i) (by omega)]
  simp

theorem Dag.Cons.val_node' (hc : d.Cons V m0 mf) {i : Nat} {n : Node} (hn : d.nodes[i]? = some n)
    (hv : n.op ≠ .var) (w : Nat) : (Arg.node i).val V w = (n.sem i (fun _ => 0) V).setWidth w := by
  obtain ⟨-, h2, -⟩ := hc.at hn
  simp only [Arg.val]
  rw [h2 hv]

theorem Node.sem_extract {n : Node} {lo : Nat} (h : n.op = .extract lo) (k : Nat) (env : Nat → Nat)
    (get : Nat → PBV) : n.sem k env get = (n.a.val get n.aw).extractLsb' lo n.w := by
  obtain ⟨op, w, aw, a, b, c⟩ := n; subst h; rfl

theorem Node.sem_zext {n : Node} (h : n.op = .zext) (k : Nat) (env : Nat → Nat)
    (get : Nat → PBV) : n.sem k env get = (n.a.val get n.aw).setWidth n.w := by
  obtain ⟨op, w, aw, a, b, c⟩ := n; subst h; rfl

theorem Node.sem_concat {n : Node} (h : n.op = .concat) (k : Nat) (env : Nat → Nat)
    (get : Nat → PBV) :
    n.sem k env get = (n.a.val get n.aw ++ n.b.val get (n.w - n.aw)).setWidth n.w := by
  obtain ⟨op, w, aw, a, b, c⟩ := n; subst h; rfl

theorem Node.sem_ite {n : Node} (h : n.op = .ite) (k : Nat) (env : Nat → Nat)
    (get : Nat → PBV) :
    n.sem k env get = bif (n.c.val get 1).getLsbD 0 then n.a.val get n.w else n.b.val get n.w := by
  obtain ⟨op, w, aw, a, b, c⟩ := n; subst h; rfl

theorem Node.sem_shl {n : Node} (h : n.op = .shl) (k : Nat) (env : Nat → Nat)
    (get : Nat → PBV) :
    n.sem k env get = n.a.val get n.w <<< n.b.val get n.w := by
  obtain ⟨op, w, aw, a, b, c⟩ := n; subst h; rfl

private theorem shl_ofNat_eq {w k : Nat} (hk : k < w) (x : BitVec w) :
    x <<< BitVec.ofNat w k = x <<< k := by
  have hk2 : k < 2 ^ w := Nat.lt_trans hk Nat.lt_two_pow_self
  change x <<< (BitVec.ofNat w k).toNat = x <<< k
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk2]

theorem extract_node {aw lo w : Nat} {a r : Arg}
    (h : d.node { op := .extract lo, w, aw, a } = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf → r.val V w = (a.val V aw).extractLsb' lo w :=
  node_val (by simp) h

theorem extractF_val (fuel : Nat) : ∀ {d d' : Dag} {aw lo w : Nat} {a r : Arg},
    d.extractF fuel aw lo w a = (d', r) →
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf → r.val V w = (a.val V aw).extractLsb' lo w := by
  induction fuel with
  | zero =>
    intro d d' aw lo w a r h; unfold Dag.extractF at h
    split at h
    · rename_i hs; simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; obtain ⟨rfl, rfl⟩ := hs
      exact ⟨Dag.Sub.refl _, fun V _ _ _ => BitVec.extractLsb'_eq_self.symm⟩
    · exact extract_node h
  | succ fuel ih =>
    intro d d' aw lo w a r h; unfold Dag.extractF at h
    split at h
    · rename_i hs; simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; obtain ⟨rfl, rfl⟩ := hs
      exact ⟨Dag.Sub.refl _, fun V _ _ _ => BitVec.extractLsb'_eq_self.symm⟩
    split at h
    · rename_i _ _ f' i hf; obtain rfl : fuel = f' := Nat.succ.inj hf
      split at h
      · rename_i n hn
        split at h
        · rename_i hwl; obtain ⟨rfl, hlw⟩ := hwl
          have hsem : ∀ V m0 mf, d.Cons V m0 mf → n.op ≠ .var →
              (Arg.node i).val V n.w = n.sem i (fun _ => 0) V := fun V m0 mf hc hv => by
            rw [hc.val_node' hn hv, BitVec.setWidth_eq]
          have hstep : ∀ {aw' lo' a'}, d.extractF fuel aw' lo' w a' = (d', r) →
              (∀ V m0 mf, d.Cons V m0 mf → (a'.val V aw').extractLsb' lo' w = ((Arg.node i).val V n.w).extractLsb' lo w) →
              d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf → r.val V w = ((Arg.node i).val V n.w).extractLsb' lo w :=
            fun hr heq => let ⟨hs, hv⟩ := ih hr; ⟨hs, fun V m0 mf hc => (hv V m0 mf hc).trans (heq V m0 mf (hc.mono hs))⟩
          split at h
          · rename_i lo0 hop
            exact hstep h fun V m0 mf hc => by
              rw [hsem V m0 mf hc (by simp [hop]), Node.sem_extract hop, Rewrite.extract_extract _ _ _ _ _ (by omega)]
          · rename_i hop
            split at h
            · rename_i hle
              split at h
              · exact hstep h fun V m0 mf hc => by
                  rw [hsem V m0 mf hc (by simp [hop]), Node.sem_zext hop, Rewrite.extract_zext _ _ _ _ hle (by omega)]
              · split at h
                · rename_i hlo; simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
                  exact ⟨Dag.Sub.refl _, fun V m0 mf hc => by
                    rw [hsem V m0 mf hc (by simp [hop]), Node.sem_zext hop, ex_zext0 _ hlo]; rfl⟩
                · exact extract_node h
            · exact extract_node h
          · rename_i hop
            split at h
            · rename_i hle
              split at h
              · exact hstep h fun V m0 mf hc => by
                  rw [hsem V m0 mf hc (by simp [hop]), Node.sem_concat hop,
                    Rewrite.extract_zext _ _ _ _ (by omega) (by omega), Rewrite.extract_concat_lo _ _ _ _ (by omega)]
              · split at h
                · rename_i _ hlo2
                  exact hstep h fun V m0 mf hc => by
                    rw [hsem V m0 mf hc (by simp [hop]), Node.sem_concat hop,
                      Rewrite.extract_zext _ _ _ _ (by omega) (by omega), Rewrite.extract_concat_hi _ _ _ _ hlo2]
                · exact extract_node h
            · exact extract_node h
          · rename_i hop
            split at h
            · rename_i k hb
              split at h
              · rename_i hkw
                split at h
                · rename_i hlo; simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
                  exact ⟨Dag.Sub.refl _, fun V m0 mf hc => by
                    rw [hsem V m0 mf hc (by simp [hop]), Node.sem_shl hop, hb]
                    simp only [Arg.val, shl_ofNat_eq hkw, Rewrite.extract_shl_lo _ k lo w hlo]⟩
                · split at h
                  · rename_i _ hklo
                    exact hstep h fun V m0 mf hc => by
                      rw [hsem V m0 mf hc (by simp [hop]), Node.sem_shl hop, hb]
                      simp only [Arg.val, shl_ofNat_eq hkw, Rewrite.extract_shl_hi _ k lo w hklo hlw]
                  · exact extract_node h
              · exact extract_node h
            · exact extract_node h
          · exact extract_node h
        · exact extract_node h
      · exact extract_node h
    · exact extract_node h

theorem extract_val {aw lo w : Nat} {a r : Arg} (h : d.extract aw lo w a = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf → r.val V w = (a.val V aw).extractLsb' lo w :=
  extractF_val 64 h

/-! ### Concatenations -/

private theorem cat_ex {m hw' lw hw w l1 l2 : Nat} (X : BitVec m) (hh : hw' = hw) (hl : lw = w - hw)
    (hle : hw ≤ w) (h2 : l2 = l1 + (w - hw)) :
    ((X.extractLsb' l2 hw').setWidth hw ++ (X.extractLsb' l1 lw).setWidth (w - hw)).setWidth w =
      X.extractLsb' l1 w := by
  subst hh hl h2
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', hi,
    decide_true, Bool.true_and]
  split
  · simp_all
  · simp only [show i - (w - hw') < hw' by omega, decide_true, Bool.true_and,
      show l1 + (w - hw') + (i - (w - hw')) = l1 + i by omega]

theorem Arg.val_setWidth_of_eq (a : Arg) (V : Nat → PBV) {w1 w2 : Nat} (h : w1 = w2) :
    (a.val V w1).setWidth w2 = a.val V w2 := by
  subst h; exact BitVec.setWidth_eq _

theorem concat_node {hw w : Nat} {hi lo r : Arg}
    (h : d.node { op := .concat, w, aw := hw, a := hi, b := lo } = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf →
      r.val V w = (hi.val V hw ++ lo.val V (w - hw)).setWidth w :=
  node_val (by simp) h

theorem concatF_val (fuel : Nat) : ∀ {d d' : Dag} {hw w : Nat} {hi lo r : Arg},
    d.concatF fuel hw w hi lo = (d', r) →
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf →
      r.val V w = (hi.val V hw ++ lo.val V (w - hw)).setWidth w := by
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ h; exact concat_node h
  | succ fuel ih =>
    intro d d' hw w hi lo r h; unfold Dag.concatF at h
    split at h <;> try exact concat_node h
    rename_i f' i j hf; obtain rfl : fuel = f' := Nat.succ.inj hf
    split at h <;> try exact concat_node h
    rename_i nh nl hnh hnl
    split at h <;> try exact concat_node h
    rename_i hcond; obtain ⟨hhw, hlw, hle⟩ := hcond
    split at h <;> try exact concat_node h
    · rename_i l2 l1 hoph hopl
      split at h <;> try exact concat_node h
      rename_i heq; simp only [Bool.and_eq_true, beq_iff_eq] at heq
      obtain ⟨⟨ha, haw⟩, h2⟩ := heq
      obtain ⟨hs, hv⟩ := extractF_val fuel h
      refine ⟨hs, fun V m0 mf hc => ?_⟩
      have hc0 := hc.mono hs
      rw [hv V m0 mf hc, hc0.val_node' hnh (by simp [hoph]), hc0.val_node' hnl (by simp [hopl]),
        Node.sem_extract hoph, Node.sem_extract hopl, ← ha, ← haw]
      exact (cat_ex _ hhw hlw hle h2).symm
    · rename_i hoph hopl
      split at h <;> try exact concat_node h
      rename_i hcc; simp only [beq_iff_eq] at hcc
      rcases h1 : d.concatF fuel hw w nh.a nl.a with ⟨d1, x⟩; rw [h1] at h; dsimp only at h
      rcases h2 : d1.concatF fuel hw w nh.b nl.b with ⟨d2, y⟩; rw [h2] at h; dsimp only at h
      obtain ⟨hs1, hv1⟩ := ih h1; obtain ⟨hs2, hv2⟩ := ih h2; obtain ⟨hs3, hv3⟩ := ite_val h
      refine ⟨hs1.trans (hs2.trans hs3), fun V m0 mf hc => ?_⟩
      have hc2 := hc.mono hs3; have hc1 := hc2.mono hs2; have hc0 := hc1.mono hs1
      rw [hv3 V m0 mf hc, hc0.val_node' hnh (by simp [hoph]), hc0.val_node' hnl (by simp [hopl]),
        Node.sem_ite hoph, Node.sem_ite hopl, ← hcc]
      cases (nh.c.val V 1).getLsbD 0
      · simp only [Bool.cond_false]; rw [hv2 V m0 mf hc2, Arg.val_setWidth_of_eq _ _ hhw, Arg.val_setWidth_of_eq _ _ hlw]
      · simp only [Bool.cond_true]; rw [hv1 V m0 mf hc1, Arg.val_setWidth_of_eq _ _ hhw, Arg.val_setWidth_of_eq _ _ hlw]

theorem concat_val {hw w : Nat} {hi lo r : Arg} (h : d.concat hw w hi lo = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf →
      r.val V w = (hi.val V hw ++ lo.val V (w - hw)).setWidth w :=
  concatF_val 1024 h

/-! ### Bit-packing & binary operations -/

theorem zextOf_val {w aw : Nat} {a x : Arg} (h : d.zextOf w a = some (aw, x))
    (hs : d.Sub d') (hc : d'.Cons V m0 mf) :
    aw < w ∧ a.val V w = (x.val V aw).setWidth w := by
  unfold Dag.zextOf at h
  prove_split_some at h; rename_i i; prove_split_some at h; rename_i n hn; prove_split_some at h; rename_i hcond
  obtain ⟨hop, rfl, hlt⟩ := hcond
  simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
  exact ⟨hlt, by rw [(hc.mono hs).val_node hn (by rw [hop]; nofun), Node.sem_zext hop]⟩

theorem shlZextOf_val {w k : Nat} {a hi : Arg} (h : d.shlZextOf w a = some (k, hi))
    (hs : d.Sub d') (hc : d'.Cons V m0 mf) :
    0 < k ∧ k < w ∧ a.val V w = (hi.val V (w - k)).setWidth w <<< k := by
  unfold Dag.shlZextOf at h
  prove_split_some at h; rename_i i; prove_split_some at h; rename_i n hn; prove_split_some at h; rename_i hcond
  obtain ⟨hop, rfl⟩ := hcond
  prove_split_some at h; rename_i k0 hb; prove_split_some at h; rename_i hk
  prove_split_some at h; rename_i aw hi0 hz; prove_split_some at h; rename_i haw
  simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; subst haw
  obtain ⟨-, hza⟩ := zextOf_val hz hs hc
  exact ⟨hk.1, hk.2, by
    rw [(hc.mono hs).val_node hn (by rw [hop]; nofun), Node.sem_shl hop, hb, Arg.val_imm,
      shl_ofNat_eq hk.2, hza]⟩

theorem shlImmOf_val {w k : Nat} {a x : Arg} (h : d.shlImmOf w a = some (k, x))
    (hs : d.Sub d') (hc : d'.Cons V m0 mf) :
    k < w ∧ a.val V w = x.val V w <<< k := by
  unfold Dag.shlImmOf at h
  prove_split_some at h; rename_i i; prove_split_some at h; rename_i n hn; prove_split_some at h; rename_i hcond
  obtain ⟨hop, rfl⟩ := hcond
  prove_split_some at h; rename_i k0 hb; prove_split_some at h; rename_i hkw
  simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
  exact ⟨hkw, by rw [(hc.mono hs).val_node hn (by rw [hop]; nofun), Node.sem_shl hop, hb, Arg.val_imm,
    shl_ofNat_eq hkw]⟩

private theorem concat_sub_lo_eq {w k : Nat} (hkw : k < w) (hi : BitVec (w - k)) (lo : Arg)
    (V : Nat → PBV) :
    (hi ++ lo.val V (w - (w - k))).setWidth w = (hi ++ lo.val V k).setWidth w := by
  have hsub : w - (w - k) = k := by omega
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_append, hi', decide_true, Bool.true_and, hsub]
  split
  · rename_i hik
    cases lo with
    | node j =>
      simp only [Arg.val, BitVec.getLsbD_setWidth, hik, decide_true, Bool.true_and, hsub]
    | imm v =>
      simp only [Arg.val, BitVec.getLsbD_ofNat, hik, decide_true, Bool.true_and, hsub]
  · rfl

theorem bin_val {op : Op} {w : Nat} {a b r : Arg} (hn : op ≠ .var) (h : d.bin op w a b = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf →
      r.val V w = ({ op, w, a, b } : Node).sem 0 (fun _ => 0) V := by
  have hpack : ∀ (isOr : Bool),
      (match d.shlZextOf w a, d.zextOf w b with
       | some (k, hi), some (k', lo) =>
         if k = k' then d.concat (w - k) w hi lo
         else d.node { op := if isOr then .or else .add, w, a, b }
       | _, _ =>
         match d.shlZextOf w b, d.zextOf w a with
         | some (k, hi), some (k', lo) =>
           if k = k' then d.concat (w - k) w hi lo
           else d.node { op := if isOr then .or else .add, w, a, b }
         | _, _ => d.node { op := if isOr then .or else .add, w, a, b }) = (d', r) →
      d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf →
        r.val V w = ({ op := if isOr then .or else .add, w, a, b } : Node).sem 0 (fun _ => 0) V := by
    intro isOr hp
    have hop_ne : (if isOr then Op.or else Op.add) ≠ .var := by cases isOr <;> simp
    have hpack1 : ∀ {x y : Arg} {k : Nat} {hi lo : Arg},
        d.shlZextOf w x = some (k, hi) → d.zextOf w y = some (k, lo) →
        d.concat (w - k) w hi lo = (d', r) →
        (∀ V, ({ op := if isOr then .or else .add, w, a := x, b := y } : Node).sem 0 (fun _ => 0) V =
              ({ op := if isOr then .or else .add, w, a, b } : Node).sem 0 (fun _ => 0) V) →
        d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf →
          r.val V w = ({ op := if isOr then .or else .add, w, a, b } : Node).sem 0 (fun _ => 0) V := by
      intro x y k hi lo hsh hz hc' hcomm
      obtain ⟨hs, hv⟩ := concat_val hc'
      refine ⟨hs, fun V m0 mf hc => ?_⟩
      obtain ⟨hk0, hkw, hx⟩ := shlZextOf_val hsh hs hc
      obtain ⟨-, hy⟩ := zextOf_val hz hs hc
      rw [hv V m0 mf hc, concat_sub_lo_eq hkw, ← hcomm V]
      cases isOr
      · simp only [Bool.false_eq_true, ↓reduceIte, Node.sem, hx, hy]
        exact (Rewrite.add_shl_zext_concat hk0 hkw _ _).symm
      · simp only [↓reduceIte, Node.sem, hx, hy]
        exact (Rewrite.or_shl_zext_concat hk0 hkw _ _).symm
    split at hp
    · rename_i k hi k' lo hsh hz
      split at hp
      · subst ‹k = k'›; exact hpack1 hsh hz hp fun _ => rfl
      · exact node_val hop_ne hp
    · split at hp
      · rename_i k hi k' lo hsh hz
        split at hp
        · subst ‹k = k'›; exact hpack1 hsh hz hp fun V => by
            cases isOr <;> simp [Node.sem, BitVec.add_comm, BitVec.or_comm]
        · exact node_val hop_ne hp
      · exact node_val hop_ne hp
  unfold Dag.bin at h
  split at h
  all_goals
    first
    | exact node_val hn h
    | exact hpack true h
    | exact hpack false h
    | (simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
       exact ⟨Dag.Sub.refl _, fun V _ _ _ => by simp [Node.sem]⟩)
    | (split at h
       · rename_i k y hsh
         split at h
         · rename_i hm
           simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
           refine ⟨Dag.Sub.refl _, fun V m0 mf hc => ?_⟩
           obtain ⟨hkw, hx⟩ := shlImmOf_val hsh (Dag.Sub.refl _) hc
           simp only [maskCoversUpper, beq_iff_eq] at hm
           simp only [Node.sem, Arg.val_imm, hx]
           first
           | exact (Rewrite.and_shl_mask_of_upper hkw hm (y.val V w)).symm
           | (rw [BitVec.and_comm]; exact (Rewrite.and_shl_mask_of_upper hkw hm (y.val V w)).symm)
         · exact node_val hn h
       · exact node_val hn h)

theorem holds_imm (v : Nat) (V : Nat → PBV) : holds V (.imm v) ↔ v % 2 = 1 := by
  simp only [holds, Arg.val_imm, getLsbD_ofNat_one, decide_eq_true_eq]

theorem not1_val {a r : Arg} (h : d.not1 a = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf → (holds V r ↔ ¬ holds V a) := by
  obtain ⟨hs, hv⟩ := un_val (by simp) h
  refine ⟨hs, fun V m0 mf hc => ?_⟩
  simp only [holds, hv V m0 mf hc, Node.sem, BitVec.getLsbD_not]
  simp

theorem and1_val {a b r : Arg} (h : d.and1 a b = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf → (holds V r ↔ holds V a ∧ holds V b) := by
  unfold Dag.and1 at h
  split at h
  · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨Dag.Sub.refl _, fun V _ _ _ => by simp [holds_imm]⟩
  · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨Dag.Sub.refl _, fun V _ _ _ => by simp [holds_imm]⟩
  · obtain ⟨hs, hv⟩ := bin_val (by simp) h
    refine ⟨hs, fun V m0 mf hc => ?_⟩
    simp only [holds, hv V m0 mf hc, Node.sem, BitVec.getLsbD_and, Bool.and_eq_true]

theorem or1_val {a b r : Arg} (h : d.or1 a b = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf → (holds V r ↔ holds V a ∨ holds V b) := by
  unfold Dag.or1 at h
  split at h
  · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨Dag.Sub.refl _, fun V _ _ _ => by simp [holds_imm]⟩
  · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨Dag.Sub.refl _, fun V _ _ _ => by simp [holds_imm]⟩
  · obtain ⟨hs, hv⟩ := bin_val (by simp) h
    refine ⟨hs, fun V m0 mf hc => ?_⟩
    simp only [holds, hv V m0 mf hc, Node.sem, BitVec.getLsbD_or, Bool.or_eq_true]

theorem imp_val {a b r : Arg} (h : d.imp a b = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf → (holds V r ↔ (holds V a → holds V b)) := by
  rcases h1 : d.not1 a with ⟨d1, na⟩
  simp only [Dag.imp, h1] at h
  obtain ⟨hs1, hv1⟩ := not1_val h1
  obtain ⟨hs2, hv2⟩ := or1_val h
  refine ⟨hs1.trans hs2, fun V m0 mf hc => ?_⟩
  rw [hv2 V m0 mf hc, hv1 V m0 mf (hc.mono hs2)]
  by_cases ha : holds V a <;> simp [ha]

/-- The value `addImm` reads: `a` is `x + c`. -/
theorem addImm_val {w : Nat} {a x : Arg} {c : Nat} (h : d.addImm w a = some (x, c))
    (hs : d.Sub d') (hc : d'.Cons V m0 mf) : a.val V w = x.val V w + BitVec.ofNat w c := by
  unfold Dag.addImm at h
  prove_split_some at h; rename_i i; prove_split_some at h; rename_i n hn; prove_split_some at h; rename_i hw
  obtain ⟨op, nw, aw, na, nb, nc⟩ := n; simp only at hw h; subst hw
  prove_split_some at h
  all_goals (simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rw [(hc.mono hs).val_node hn (by nofun)])
  · rfl
  · exact BitVec.add_comm _ _
  · apply BitVec.eq_of_toNat_eq
    simp only [Node.sem, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Arg.val]
    rw [Nat.add_mod_mod, Nat.add_comm]

theorem eqImm_val {w : Nat} {a r : Arg} {j : Nat} (h : d.eqImm w a j = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf → (holds V r ↔ a.val V w = BitVec.ofNat w j) := by
  unfold Dag.eqImm at h
  split at h
  · rename_i aw x hz
    have hval : ∀ {d''} V m0 mf, d''.Cons V m0 mf → d.Sub d'' → (a.val V w).toNat = (x.val V aw).toNat := by
      intro d'' V m0 mf hc hs
      obtain ⟨hlt, hza⟩ := zextOf_val hz hs hc
      rw [hza, BitVec.toNat_setWidth]
      exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (x.val V aw).isLt (Nat.pow_le_pow_right (by omega) (by omega)))
    split at h
    · rename_i hj
      obtain ⟨hs, hv⟩ := cmp_val (by simp) h
      refine ⟨hs, fun V m0 mf hc => ?_⟩
      have hc' : ((Arg.imm (j % 2 ^ w)).val V aw).toNat = j % 2 ^ w := by
        rw [Arg.val, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj]
      simp only [holds, hv V m0 mf hc, Node.sem]; simp only [BitVec.getLsbD_setWidth, Nat.lt_one_iff,
        decide_true, Bool.true_and, BitVec.getLsbD_ofBool, beq_iff_eq]
      constructor
      · intro he; apply BitVec.eq_of_toNat_eq; rw [hval V m0 mf hc hs, he, hc', BitVec.toNat_ofNat]
      · intro he; apply BitVec.eq_of_toNat_eq
        have := congrArg BitVec.toNat he; rw [hval V m0 mf hc hs, BitVec.toNat_ofNat] at this; rw [this, hc']
    · rename_i hj
      simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      refine ⟨Dag.Sub.refl _, fun V m0 mf hc => ⟨fun hh => by simp [holds, Arg.val] at hh, fun he => ?_⟩⟩
      have := congrArg BitVec.toNat he
      rw [hval V m0 mf hc (Dag.Sub.refl _), BitVec.toNat_ofNat] at this
      have := (x.val V aw).isLt; omega
  · obtain ⟨hs, hv⟩ := cmp_val (by simp) h
    refine ⟨hs, fun V m0 mf hc => ?_⟩
    simp only [holds, hv V m0 mf hc, Node.sem]; simp [Arg.val]

theorem eq_val {w : Nat} {a b r : Arg} (h : d.eq w a b = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf → (holds V r ↔ a.val V w = b.val V w) := by
  unfold Dag.eq at h
  split at h
  · rename_i hab
    simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    simp only [beq_iff_eq] at hab; subst hab
    exact ⟨Dag.Sub.refl _, fun V _ _ _ => by simp [holds_imm]⟩
  split at h
  · rename_i j _
    split at h
    · rename_i x c hadd
      obtain ⟨hs, hv⟩ := eqImm_val h
      refine ⟨hs, fun V m0 mf hc => ?_⟩
      rw [hv V m0 mf hc, addImm_val hadd (Dag.Sub.refl _) (hc.mono hs)]
      have hsub : BitVec.ofNat w ((j + (2 ^ w - c % 2 ^ w)) % 2 ^ w) =
          BitVec.ofNat w j - BitVec.ofNat w c := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ofNat, BitVec.toNat_sub, Nat.mod_mod]
        rw [Nat.add_mod_mod, Nat.add_comm]
      rw [hsub, BitVec.eq_sub_iff_add_eq]
      rfl
    · obtain ⟨hs, hv⟩ := eqImm_val h
      exact ⟨hs, fun V m0 mf hc => hv V m0 mf hc⟩
  · obtain ⟨hs, hv⟩ := cmp_val (by simp) h
    refine ⟨hs, fun V m0 mf hc => ?_⟩
    simp only [holds, hv V m0 mf hc, Node.sem]
    simp

theorem all_val {xs : List Arg} {r : Arg} (h : d.all xs = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf → (holds V r ↔ ∀ x ∈ xs, holds V x) := by
  suffices ∀ (xs : List Arg) (d : Dag) (acc : Arg) (d' : Dag) (r : Arg),
      xs.foldl (fun (p : Dag × Arg) x => p.1.and1 p.2 x) (d, acc) = (d', r) →
      d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf → (holds V r ↔ holds V acc ∧ ∀ x ∈ xs, holds V x) by
    obtain ⟨hs, hv⟩ := this xs d (.imm 1) d' r h
    exact ⟨hs, fun V m0 mf hc => by rw [hv V m0 mf hc]; simp [holds_imm]⟩
  intro xs
  induction xs with
  | nil =>
    intro d acc d' r h
    simp only [List.foldl_nil, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨Dag.Sub.refl _, fun V _ _ _ => by simp⟩
  | cons x xs ih =>
    intro d acc d' r h
    simp only [List.foldl_cons] at h
    rcases h1 : d.and1 acc x with ⟨d1, acc1⟩
    rw [h1] at h
    obtain ⟨hs1, hv1⟩ := and1_val h1
    obtain ⟨hs2, hv2⟩ := ih d1 acc1 d' r h
    refine ⟨hs1.trans hs2, fun V m0 mf hc => ?_⟩
    rw [hv2 V m0 mf hc, hv1 V m0 mf (hc.mono hs2)]
    simp only [List.forall_mem_cons]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩

/-! ### Bit-exact commutativity of opaque float operations (`Opq.commAB`) -/

private theorem bool_bne_comm (a b : Bool) : (a != b) = (b != a) := by
  cases a <;> cases b <;> rfl

private theorem sign_mul_comm (a b : Float.Model.UnpackedFloat.Sign) : a * b = b * a := by
  cases a <;> cases b <;> rfl

private theorem unpacked_add_comm (f : Float.Model.Format)
    (a b : Float.Model.UnpackedFloat) :
    Float.Model.UnpackedFloat.add f a b = Float.Model.UnpackedFloat.add f b a := by
  cases a <;> cases b <;> simp only [Float.Model.UnpackedFloat.add]
  · rename_i s1 s2; cases s1 <;> cases s2 <;> rfl
  · rename_i s1 s2; cases s1 <;> cases s2 <;> rfl
  · rename_i s1 m1 e1 h1 s2 m2 e2 h2
    simp only [Int.min_comm e1 e2, Int.add_comm]

private theorem unpacked_mul_comm (f : Float.Model.Format)
    (a b : Float.Model.UnpackedFloat) :
    Float.Model.UnpackedFloat.mul f a b = Float.Model.UnpackedFloat.mul f b a := by
  cases a <;> cases b <;>
    simp only [Float.Model.UnpackedFloat.mul, sign_mul_comm, Nat.mul_comm, Int.add_comm]

private theorem exactMul_comm (a b : Sem.FloatSpec.UF) :
    Sem.FloatSpec.exactMul a b = Sem.FloatSpec.exactMul b a := by
  cases a <;> cases b <;>
    simp only [Sem.FloatSpec.exactMul, sign_mul_comm, Nat.mul_comm, Int.add_comm]

private theorem addFin_comm (rnd : Sem.Float.Rnd) (sa : Bool) (ma : UInt64) (ea : Int)
    (sb : Bool) (mb : UInt64) (eb : Int)
    (hma : ma.log2.toNat + 1 ≤ 62) (hmb : mb.log2.toNat + 1 ≤ 62) :
    Sem.Float.addFin rnd sa ma ea sb mb eb = Sem.Float.addFin rnd sb mb eb sa ma ea := by
  have hsh0 : ∀ x : UInt64, x <<< (0 : Nat).toUInt64 = x := fun _ => UInt64.shiftLeft_zero
  unfold Sem.Float.addFin
  cases hma0 : (ma == 0) <;> cases hmb0 : (mb == 0) <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_comm]
  rcases Int.lt_trichotomy ea eb with hlt | rfl | hgt
  · simp only [hlt, show ¬ (eb < ea) by omega, ↓reduceIte]
  · simp only [show ¬ (ea < ea) by omega, ↓reduceIte, Int.sub_self, Int.toNat_zero, Nat.add_zero, hma, hmb, hsh0]
    cases sa <;> cases sb <;>
      simp only [beq_self_eq_true, beq_iff_eq, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, UInt64.add_comm]
    all_goals (
      by_cases h1 : ma > mb
      · have h2 : ¬ (mb > ma) := fun h2 => Nat.lt_asymm h1 h2
        simp only [h1, h2, ↓reduceIte]
      · by_cases h2 : mb > ma <;> simp only [h1, h2, ↓reduceIte])
  · simp only [hgt, show ¬ (ea < eb) by omega, ↓reduceIte]

private theorem mant_log2_le (k : IR.FKind) (hk : k ≠ .double) (x : UInt64) :
    (Sem.Float.mant k x).log2.toNat + 1 ≤ 62 := by
  have hfm_lt : (Sem.Float.fracMask k).toNat < 2 ^ 23 := by cases k <;> simp_all [Sem.Float.fracMask] <;> decide
  have hfm : (x &&& Sem.Float.fracMask k).toNat ≤ (Sem.Float.fracMask k).toNat := by
    simp only [UInt64.toNat_and]; exact Nat.and_le_right
  have hlt : (Sem.Float.mant k x).toNat < 2 ^ 24 := by
    unfold Sem.Float.mant
    split
    · omega
    · simp only [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl]; omega
  have hlog : (Sem.Float.mant k x).log2.toNat < 24 := by
    change (Sem.Float.mant k x).toNat.log2 < 24
    rcases Nat.eq_zero_or_pos (Sem.Float.mant k x).toNat with h0 | hpos
    · rw [h0]; decide
    · exact (Nat.log2_lt (Nat.ne_of_gt hpos)).2 hlt
  omega

private theorem inf_eq_of_lt (k : IR.FKind) (hk : k ≠ .double) {a b : UInt64}
    (ha : a.toNat < 2 ^ k.bits) (hb : b.toNat < 2 ^ k.bits)
    (hia : Sem.Float.isInf k a = true) (hib : Sem.Float.isInf k b = true)
    (hneg : Sem.Float.neg k a = Sem.Float.neg k b) : a = b := by
  have hbits : ∀ (m : Nat) (sb am : UInt64),
      m + 1 ≤ 64 → sb.toNat = 2 ^ m → am.toNat = 2 ^ m - 1 →
      a.toNat < 2 ^ (m + 1) → b.toNat < 2 ^ (m + 1) →
      a &&& am = b &&& am → (a &&& sb != 0) = (b &&& sb != 0) → a = b := by
    intro m sb am hm hsb ham ha' hb' hlow hsgn
    have hmod : a.toNat % 2 ^ m = b.toNat % 2 ^ m := by
      have := congrArg UInt64.toNat hlow
      simpa only [UInt64.toNat_and, ham, Nat.and_two_pow_sub_one_eq_mod] using this
    have hdiv_val : ∀ x : UInt64, x.toNat < 2 ^ (m + 1) →
        x.toNat / 2 ^ m = if 2 ^ m ≤ x.toNat then 1 else 0 := fun x hx => by
      have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ]; omega
      have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
      by_cases hle : 2 ^ m ≤ x.toNat
      · simp only [hle, ↓reduceIte]; exact Nat.div_eq_of_lt_le (by omega) (by omega)
      · simp only [hle, ↓reduceIte]; exact Nat.div_eq_of_lt (by omega)
    have hmsb : ∀ x : UInt64, x.toNat < 2 ^ (m + 1) → ((x &&& sb != 0) = true ↔ 2 ^ m ≤ x.toNat) := fun x hx => by
      have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
      have hand : x.toNat &&& 2 ^ m = if 2 ^ m ≤ x.toNat then 2 ^ m else 0 := by
        apply Nat.eq_of_testBit_eq; intro j
        rw [Nat.testBit_and, Nat.testBit_two_pow]
        by_cases hjm : m = j
        · subst hjm; rw [Nat.testBit_eq_decide_div_mod_eq, hdiv_val x hx]
          by_cases hle : 2 ^ m ≤ x.toNat <;> simp [hle, Nat.testBit_two_pow]
        · by_cases hle : 2 ^ m ≤ x.toNat <;> simp [hle, hjm]
      have hne0 : (x &&& sb != 0) = true ↔ (x &&& sb).toNat ≠ 0 := by
        simp [bne_iff_ne, ← UInt64.toNat_inj]
      rw [hne0, UInt64.toNat_and, hsb, hand]; split <;> omega
    have hge : 2 ^ m ≤ a.toNat ↔ 2 ^ m ≤ b.toNat := by
      rw [← hmsb a ha', ← hmsb b hb', hsgn]
    have hda := Nat.div_add_mod a.toNat (2 ^ m); have hdb := Nat.div_add_mod b.toNat (2 ^ m)
    rw [hdiv_val a ha'] at hda; rw [hdiv_val b hb'] at hdb
    apply UInt64.toNat_inj.mp
    by_cases ha_ge : 2 ^ m ≤ a.toNat
    · have hb_ge := hge.mp ha_ge; simp only [ha_ge, hb_ge, ↓reduceIte, Nat.mul_one] at hda hdb; omega
    · have hb_ge := mt hge.mpr ha_ge; simp only [ha_ge, hb_ge, ↓reduceIte, Nat.mul_zero, Nat.zero_add] at hda hdb; omega
  cases k with
  | half | bfloat =>
    simp only [Sem.Float.isInf, Sem.Float.absMask, Sem.Float.infBits, beq_iff_eq] at hia hib
    simp only [Sem.Float.neg, Sem.Float.signBit] at hneg
    exact hbits 15 0x8000 0x7FFF (by omega) rfl rfl ha hb (hia.trans hib.symm) hneg
  | float =>
    simp only [Sem.Float.isInf, Sem.Float.absMask, Sem.Float.infBits, beq_iff_eq] at hia hib
    simp only [Sem.Float.neg, Sem.Float.signBit] at hneg
    exact hbits 31 0x80000000 0x7FFFFFFF (by omega) rfl rfl ha hb (hia.trans hib.symm) hneg
  | double => exact absurd rfl hk

private theorem flush_toNat_lt (k : IR.FKind) (x : UInt64) (hx : x.toNat < 2 ^ k.bits) :
    (Sem.Float.flush k x).toNat < 2 ^ k.bits := by
  unfold Sem.Float.flush
  split
  · rw [UInt64.toNat_and]
    exact Nat.lt_of_le_of_lt Nat.and_le_left hx
  · exact hx

private theorem addR_comm (k : IR.FKind) (hk : k ≠ .double) (rnd : Sem.Float.Rnd) (a b : UInt64)
    (ha : a.toNat < 2 ^ k.bits) (hb : b.toNat < 2 ^ k.bits) :
    Sem.Float.addR k rnd a b = Sem.Float.addR k rnd b a := by
  unfold Sem.Float.addR
  rw [Bool.or_comm (Sem.Float.isNaN k b)]
  by_cases hnan : (Sem.Float.isNaN k a || Sem.Float.isNaN k b) = true
  · simp only [hnan, ↓reduceIte]
  · simp only [hnan, Bool.false_eq_true, ↓reduceIte]
    by_cases hia : Sem.Float.isInf k a = true
    · by_cases hib : Sem.Float.isInf k b = true
      · simp only [hia, hib, ↓reduceIte, Bool.true_and, bool_bne_comm (Sem.Float.neg k b)]
        by_cases hne : (Sem.Float.neg k a != Sem.Float.neg k b) = true
        · simp only [hne, ↓reduceIte]
        · simp only [hne, Bool.false_eq_true, ↓reduceIte]
          have hneg : Sem.Float.neg k a = Sem.Float.neg k b := by
            cases h1 : Sem.Float.neg k a <;> cases h2 : Sem.Float.neg k b <;> simp_all
          exact inf_eq_of_lt k hk ha hb hia hib hneg
      · simp only [hia, hib, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
    · by_cases hib : Sem.Float.isInf k b = true
      · simp only [hia, hib, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
      · simp only [hia, hib, Bool.false_eq_true, ↓reduceIte]
        exact addFin_comm rnd _ _ _ _ _ _ (mant_log2_le k hk a) (mant_log2_le k hk b)

private theorem mulR_comm (k : IR.FKind) (rnd : Sem.Float.Rnd) (a b : UInt64) :
    Sem.Float.mulR k rnd a b = Sem.Float.mulR k rnd b a := by
  unfold Sem.Float.mulR
  simp only [Bool.or_comm (Sem.Float.isNaN k b), Bool.or_comm (Sem.Float.isInf k b),
    Bool.or_comm (Sem.Float.isZero k b), bool_bne_comm (Sem.Float.neg k b),
    UInt64.mul_comm (Sem.Float.mant k b), Int.add_comm (Sem.Float.expo k b)]

private theorem fmaR_comm (k : IR.FKind) (rnd : Sem.Float.Rnd) (a b c : UInt64) :
    Sem.Float.fmaR k rnd a b c = Sem.Float.fmaR k rnd b a c := by
  unfold Sem.Float.fmaR
  simp only [Bool.or_comm (Sem.Float.isNaN k b) (Sem.Float.isNaN k a),
    Bool.or_comm (Sem.Float.isInf k b) (Sem.Float.isInf k a),
    Bool.or_comm (Sem.Float.isZero k b) (Sem.Float.isZero k a),
    bool_bne_comm (Sem.Float.neg k b),
    UInt64.mul_comm (Sem.Float.mant k b), Int.add_comm (Sem.Float.expo k b)]

private theorem tinyBin_mul_comm (k : IR.FKind) (a b : UInt64) :
    Sem.Float.tinyBin .mul k a b = Sem.Float.tinyBin .mul k b a := by
  simp only [Sem.Float.tinyBin, Nat.mul_comm, Int.add_comm]

private theorem tinyFma_comm (k : IR.FKind) (a b c : UInt64) :
    Sem.Float.tinyFma k a b c = Sem.Float.tinyFma k b a c := by
  simp only [Sem.Float.tinyFma, Nat.mul_comm (Sem.Float.mant k b).toNat,
    Int.add_comm (Sem.Float.expo k b), bool_bne_comm (Sem.Float.neg k b)]

/-- Bit-exact commutativity in `(x, y)` for every `Opq` constructor with `Opq.commAB o = true`,
across every valid `o.argWidth`-bit pattern (including NaNs, infinities, subnormals, and `-0.0`). -/
theorem Opq.eval_commAB (o : Opq) (h : o.commAB = true) (x y z : UInt64)
    (hx : x.toNat < 2 ^ o.argWidth 0) (hy : y.toNat < 2 ^ o.argWidth 1) :
    o.eval x y z = o.eval y x z := by
  have hfz : ∀ (k : IR.FKind) (ftz : Bool) (u : UInt64), u.toNat < 2 ^ k.bits →
      (if ftz then Sem.Float.flush k u else u).toNat < 2 ^ k.bits := fun k ftz u hu => by
    split; exact flush_toNat_lt k u hu; exact hu
  cases o with
  | fbin op k ftz =>
    cases op with
    | add =>
      simp only [Opq.argWidth] at hx hy
      cases k with
      | half => exact addR_comm .half (by decide) _ x y hx hy
      | bfloat => exact addR_comm .bfloat (by decide) _ _ _ (hfz .bfloat ftz x hx) (hfz .bfloat ftz y hy)
      | float =>
        simp only [Opq.eval, Sem.Float.binop, Sem.Float.ieeeBin]
        cases ftz
        · exact addR_comm .float (by decide) _ x y hx hy
        · simp only [↓reduceIte, Sem.Float.tinyBin]
          rw [addR_comm .float (by decide) _ _ _ (flush_toNat_lt .float x hx) (flush_toNat_lt .float y hy)]
      | double => simp only [Opq.eval, Sem.Float.binop, Sem.Float.specBin, Sem.FloatSpec.add, unpacked_add_comm]
    | mul =>
      cases k with
      | half => exact mulR_comm .half _ x y
      | bfloat => exact mulR_comm .bfloat _ _ _
      | float =>
        simp only [Opq.eval, Sem.Float.binop, Sem.Float.ieeeBin]
        cases ftz
        · exact mulR_comm .float _ x y
        · simp only [↓reduceIte]
          rw [mulR_comm .float _ (Sem.Float.flush .float x) (Sem.Float.flush .float y)]
          congr 1; funext _; exact tinyBin_mul_comm .float _ _
      | double => simp only [Opq.eval, Sem.Float.binop, Sem.Float.specBin, Sem.FloatSpec.mul, unpacked_mul_comm]
    | sub | div | rem => simp [Opq.commAB] at h
  | fma k ftz =>
    cases k with
    | double => simp only [Opq.eval, Sem.Float.fma, Sem.FloatSpec.fma, Sem.FloatSpec.fmaU, exactMul_comm]
    | half => exact fmaR_comm .half _ x y z
    | float | bfloat =>
      simp only [Opq.eval, Sem.Float.fma]; rw [fmaR_comm _ _ _ _ _]
      congr 1; funext _; rw [tinyFma_comm]
  | fcmp p k ftz =>
    have hfcmp : Sem.Float.fcmp p k ftz x y = Sem.Float.fcmp p k ftz y x := by
      cases p with
      | false | true => rfl
      | oeq | one | ord | ueq | une | uno =>
        simp only [Sem.Float.fcmp, bne]
        rw [Bool.or_comm (Sem.Float.isNaN k (Sem.Float.fz32 k ftz y))]
        try rw [BEq.comm (a := Sem.Float.key k (Sem.Float.fz32 k ftz y))]
      | _ => simp [Opq.commAB] at h
    simp only [Opq.eval, hfcmp]
  | _ => simp [Opq.commAB] at h

/-- Unconditional bit-exact commutativity of `Opq.evalA` in `(a, b)` whenever `o.commAB = true`. -/
theorem Opq.evalA_commAB (o : Opq) (h : o.commAB = true) (get : Nat → PBV) (a b c : Arg) :
    o.evalA get a b c = o.evalA get b a c := by
  have haw : o.argWidth 0 = o.argWidth 1 := by cases o <;> rfl
  have hle : o.argWidth 0 ≤ 64 := by
    cases o <;> try (simp [Opq.commAB] at h; done)
    all_goals (rename_i k _; cases k <;> simp [Opq.argWidth, IR.FKind.bits])
  have hlt : ∀ (x : Arg) (i : Nat), o.argWidth i = o.argWidth 0 →
      (UInt64.ofNat (x.val get (o.argWidth i)).toNat).toNat < 2 ^ o.argWidth i := by
    intro x i hi
    rw [hi, UInt64.toNat_ofNat']
    have h1 := (x.val get (o.argWidth 0)).isLt
    have h2 : 2 ^ o.argWidth 0 ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) hle
    rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h1 h2)]
    exact h1
  unfold Opq.evalA
  have h0 := hlt a 0 rfl
  have h1 := hlt b 1 haw.symm
  have hcomm := Opq.eval_commAB o h
    (UInt64.ofNat (a.val get (o.argWidth 0)).toNat)
    (UInt64.ofNat (b.val get (o.argWidth 1)).toNat)
    (UInt64.ofNat (c.val get (o.argWidth 2)).toNat) h0 h1
  rw [← haw] at hcomm ⊢
  exact hcomm

private theorem cachedVar_val {α : Type} [BEq α] [LawfulBEq α]
    {w : Nat} {nd : Node} {v : α} {cached : Option Nat} {r : Arg}
    {lookup : Dag → Nat → Option α} {mkNew : Dag × Arg}
    {P : (Nat → PBV) → (Loc → UInt8) → (Loc → UInt8) → Nat}
    (hw : nd.w = w)
    (hcons : ∀ d' V m0 mf i, d'.Cons V m0 mf → lookup d' i = some v → d'.nodes[i]? = some nd →
      (V i).bv.toNat = P V m0 mf)
    (hnew : mkNew = (d', r) →
      d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf → (r.val V w).toNat = P V m0 mf)
    (h : (match cached with
      | some i => if (lookup d i == some v) && (d.nodes[i]? == some nd) then (d, .node i) else mkNew
      | none => mkNew) = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf → (r.val V w).toNat = P V m0 mf := by
  split at h
  · split at h
    · rename_i i hcnd
      simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      simp only [Bool.and_eq_true, beq_iff_eq] at hcnd
      exact ⟨Dag.Sub.refl _, fun V m0 mf hc => by
        rw [hc.toNat_node hcnd.2 hw]; exact hcons d V m0 mf i hc hcnd.1 hcnd.2⟩
    · exact hnew h
  · exact hnew h

theorem opaque_val {o : Opq} {a b c r : Arg} (h : d.opaque o a b c = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf →
      (r.val V o.width).toNat = (o.evalA V a b c).toNat % 2 ^ o.width := by
  unfold Dag.opaque at h; dsimp only at h
  have hswEq : ∀ V, o.evalA V (if o.commAB && b.lt a then b else a)
      (if o.commAB && b.lt a then a else b) c = o.evalA V a b c := fun V => by
    by_cases hsw : (o.commAB && b.lt a) = true
    · simp only [hsw, ↓reduceIte]; exact (Opq.evalA_commAB o ((Bool.and_eq_true _ _).mp hsw).1 V a b c).symm
    · simp only [hsw, Bool.false_eq_true, ↓reduceIte]
  have hp : (if (o.commAB && b.lt a) = true then (b, a) else (a, b)) =
      (if (o.commAB && b.lt a) = true then b else a,
       if (o.commAB && b.lt a) = true then a else b) := by split <;> rfl
  rw [hp] at h; dsimp only at h
  generalize (if (o.commAB && b.lt a) = true then b else a) = a' at h hswEq
  generalize (if (o.commAB && b.lt a) = true then a else b) = b' at h hswEq
  split at h
  · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    refine ⟨Dag.Sub.refl _, fun V _ _ _ => ?_⟩
    simp only [Arg.val_imm, BitVec.toNat_ofNat, Nat.mod_mod]; rw [← hswEq V]; rfl
  · exact cachedVar_val (d := d) (lookup := fun d i => d.opq.get? i) (w := o.width) rfl
      (fun _ V _ _ _ hc hl hn => by rw [(hc.at hn).2.2.2.2 o hl, hswEq V])
      (fun hn' => by
        simp only [Dag.opaque.newOpaque, Prod.mk.injEq] at hn'; obtain ⟨rfl, rfl⟩ := hn'
        have hn : (d.nodes.push { op := .var, w := o.width, a := a', b := b', c })[d.nodes.size]? = _ :=
          Array.getElem?_push_size
        exact ⟨Dag.sub_push rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun k hk => get?_insert_ne _ (Nat.ne_of_lt hk)),
          fun V m0 mf hc => by rw [hc.toNat_node hn rfl, (hc.at hn).2.2.2.2 o (by simp), hswEq V]⟩) h

theorem inputByte_val {l : Loc} {r : Arg} (h : d.inputByte l = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf → (r.val V 8).toNat = (m0 l).toNat :=
  cachedVar_val (d := d) (lookup := fun d i => d.inputs.get? i) (w := 8) rfl
    (fun _ _ _ _ _ hc hl hn => (hc.at hn).2.2.1 l hl)
    (fun hn' => by
      simp only [Dag.inputByte.newInput, Prod.mk.injEq] at hn'; obtain ⟨rfl, rfl⟩ := hn'
      have hn : (d.nodes.push { op := .var, w := 8 })[d.nodes.size]? = _ := Array.getElem?_push_size
      exact ⟨Dag.sub_push rfl (fun k hk => get?_insert_ne _ (Nat.ne_of_lt hk)) (fun _ _ => rfl) (fun _ _ => rfl),
        fun V m0 mf hc => by rw [hc.toNat_node hn rfl]; exact (hc.at hn).2.2.1 l (by simp)⟩) h

theorem outByte_val {l : Loc} {r : Arg} (h : d.outByte l = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf → (r.val V 8).toNat = (mf l).toNat :=
  cachedVar_val (d := d) (lookup := fun d i => d.outputs.get? i) (w := 8) rfl
    (fun _ _ _ _ _ hc hl hn => (hc.at hn).2.2.2.1 l hl)
    (fun hn' => by
      simp only [Dag.outByte.newOutput, Prod.mk.injEq] at hn'; obtain ⟨rfl, rfl⟩ := hn'
      have hn : (d.nodes.push { op := .var, w := 8 })[d.nodes.size]? = _ := Array.getElem?_push_size
      exact ⟨Dag.sub_push rfl (fun _ _ => rfl) (fun k hk => get?_insert_ne _ (Nat.ne_of_lt hk)) (fun _ _ => rfl),
        fun V m0 mf hc => by rw [hc.toNat_node hn rfl]; exact (hc.at hn).2.2.2.1 l (by simp)⟩) h

end

end AIRLean.Prove
