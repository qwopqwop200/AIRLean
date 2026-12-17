import AIRLean.Prove.Dag
import AIRLean.Symb.Simp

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
  refine ⟨by rw [he, Dag.valN_w], fun hv => ?_, fun l hl => ?_, fun l hl => ?_, fun o ho => ?_⟩
  · rw [he]; unfold Dag.valN; split
    · contradiction
    · rfl
  · revert hm; rw [hl]
    rcases ho : d.outputs.get? k with _ | l' <;> rcases hq : d.opq.get? k with _ | o <;>
      intro hm <;> simp at hm
    have : V k = ⟨BitVec.ofNat n.w (m0 l).toNat⟩ := by rw [he]; unfold Dag.valN; simp only [hm.1, hl]
    rw [this]; simp only [ BitVec.toNat_ofNat, hm.2, uint8_toNat_mod]
  · revert hm; rw [hl]
    rcases hi : d.inputs.get? k with _ | l' <;> rcases hq : d.opq.get? k with _ | o <;>
      intro hm <;> simp at hm
    have : V k = ⟨BitVec.ofNat n.w (mf l).toNat⟩ := by rw [he]; unfold Dag.valN; simp only [hm.1, hi, hl]
    rw [this]; simp only [BitVec.toNat_ofNat, hm.2, uint8_toNat_mod]
  · revert hm; rw [ho]
    rcases hi : d.inputs.get? k with _ | l' <;> rcases ho' : d.outputs.get? k with _ | l <;>
      intro hm <;> simp at hm
    have : V k = ⟨BitVec.ofNat n.w (o.evalA V n.a n.b n.c).toNat⟩ := by
      rw [he]; unfold Dag.valN; simp only [hm.1, hi, ho', ho]
    rw [this]; simp only [BitVec.toNat_ofNat, hm.2]

set_option linter.unusedVariables false in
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

set_option linter.unusedVariables false in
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

theorem bin_val {op : Op} {w : Nat} {a b r : Arg} (hn : op ≠ .var) (h : d.bin op w a b = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf →
      r.val V w = ({ op, w, a, b } : Node).sem 0 (fun _ => 0) V := by
  unfold Dag.bin at h
  split at h <;>
    first
    | exact node_val hn h
    | (simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
       exact ⟨Dag.Sub.refl _, fun V _ _ _ => by simp [Node.sem]⟩)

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

private theorem ex_ex {m nw lo0 lo w : Nat} (y : BitVec m) (h : lo + w ≤ nw) :
    (y.extractLsb' lo0 nw).extractLsb' lo w = y.extractLsb' (lo0 + lo) w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
    show lo + i < nw by omega, Nat.add_assoc]

private theorem ex_zext {naw nw lo w : Nat} (y : BitVec naw) (h0 : naw ≤ nw) (h : lo + w ≤ naw) :
    (y.setWidth nw).extractLsb' lo w = y.extractLsb' lo w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
    show lo + i < nw by omega]

private theorem ex_zext0 {naw nw lo w : Nat} (y : BitVec naw) (h : naw ≤ lo) :
    (y.setWidth nw).extractLsb' lo w = BitVec.ofNat w 0 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_of_ge y (lo + i) (by omega)]
  simp

private theorem ex_lo {naw nw lo w : Nat} (y : BitVec naw) (z : BitVec (nw - naw)) (h : lo + w ≤ nw - naw) :
    ((y ++ z).setWidth nw).extractLsb' lo w = z.extractLsb' lo w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append, hi, decide_true, Bool.true_and,
    show lo + i < nw by omega, show lo + i < nw - naw by omega, ite_true]

private theorem ex_hi {naw nw lo w : Nat} (y : BitVec naw) (z : BitVec (nw - naw)) 
    (h1 : nw - naw ≤ lo) (h : lo + w ≤ nw) :
    ((y ++ z).setWidth nw).extractLsb' lo w = y.extractLsb' (lo - (nw - naw)) w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append, hi, decide_true, Bool.true_and,
    show lo + i < nw by omega, show ¬ lo + i < nw - naw by omega, ite_false,
    show lo + i - (nw - naw) = lo - (nw - naw) + i by omega]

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

theorem extract_node {aw lo w : Nat} {a r : Arg}
    (h : d.node { op := .extract lo, w, aw, a } = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf → r.val V w = (a.val V aw).extractLsb' lo w :=
  node_val (by simp) h

theorem extractF_val (fuel : Nat) : ∀ {d d' : Dag} {aw lo w : Nat} {a r : Arg},
    d.extractF fuel aw lo w a = (d', r) →
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf → r.val V w = (a.val V aw).extractLsb' lo w := by
  induction fuel with
  | zero =>
    intro d d' aw lo w a r h
    unfold Dag.extractF at h
    split at h
    · rename_i hs
      simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      obtain ⟨rfl, rfl⟩ := hs
      exact ⟨Dag.Sub.refl _, fun V _ _ _ => BitVec.extractLsb'_eq_self.symm⟩
    · exact extract_node h
  | succ fuel ih =>
    intro d d' aw lo w a r h
    unfold Dag.extractF at h
    split at h
    · rename_i hs
      simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      obtain ⟨rfl, rfl⟩ := hs
      exact ⟨Dag.Sub.refl _, fun V _ _ _ => BitVec.extractLsb'_eq_self.symm⟩
    split at h
    · rename_i _ _ f' i hf
      obtain rfl : fuel = f' := Nat.succ.inj hf
      split at h
      · rename_i n hn
        split at h
        · rename_i hwl
          obtain ⟨hw, hlw⟩ := hwl
          subst hw
          have hsem : ∀ V m0 mf, d.Cons V m0 mf → n.op ≠ .var →
              (Arg.node i).val V n.w = n.sem i (fun _ => 0) V := by
            intro V m0 mf hc hv
            rw [hc.val_node' hn hv, BitVec.setWidth_eq]
          split at h
          · rename_i lo0 hop
            obtain ⟨hs, hv⟩ := ih h
            refine ⟨hs, fun V m0 mf hc => ?_⟩
            rw [hv V m0 mf hc, hsem V m0 mf (hc.mono hs) (by simp [hop]), Node.sem_extract hop,
              ex_ex _ (by omega)]
          · rename_i hop
            split at h
            · rename_i hle
              split at h
              · obtain ⟨hs, hv⟩ := ih h
                refine ⟨hs, fun V m0 mf hc => ?_⟩
                rw [hv V m0 mf hc, hsem V m0 mf (hc.mono hs) (by simp [hop]), Node.sem_zext hop,
                  ex_zext _ hle (by omega)]
              · split at h
                · rename_i hlo
                  simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
                  refine ⟨Dag.Sub.refl _, fun V m0 mf hc => ?_⟩
                  rw [hsem V m0 mf hc (by simp [hop]), Node.sem_zext hop, ex_zext0 _ hlo]
                  rfl
                · exact extract_node h
            · exact extract_node h
          · rename_i hop
            split at h
            · rename_i hle
              split at h
              · obtain ⟨hs, hv⟩ := ih h
                refine ⟨hs, fun V m0 mf hc => ?_⟩
                rw [hv V m0 mf hc, hsem V m0 mf (hc.mono hs) (by simp [hop]), Node.sem_concat hop,
                  ex_lo _ _ (by omega)]
              · split at h
                · rename_i hlo1 hlo2
                  obtain ⟨hs, hv⟩ := ih h
                  refine ⟨hs, fun V m0 mf hc => ?_⟩
                  rw [hv V m0 mf hc, hsem V m0 mf (hc.mono hs) (by simp [hop]),
                    Node.sem_concat hop, ex_hi _ _ hlo2 (by omega)]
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
  | zero =>
    intro d d' hw w hi lo r h
    unfold Dag.concatF at h
    exact concat_node h
  | succ fuel ih =>
    intro d d' hw w hi lo r h
    unfold Dag.concatF at h
    split at h
    · rename_i f' i j hf
      obtain rfl : fuel = f' := Nat.succ.inj hf
      split at h
      · rename_i nh nl hnh hnl
        split at h
        · rename_i hcond
          obtain ⟨hhw, hlw, hle⟩ := hcond
          split at h
          · rename_i l2 l1 hoph hopl
            split at h
            · rename_i heq
              simp only [Bool.and_eq_true, beq_iff_eq] at heq
              obtain ⟨⟨ha, haw⟩, h2⟩ := heq
              obtain ⟨hs, hv⟩ := extractF_val fuel h
              refine ⟨hs, fun V m0 mf hc => ?_⟩
              have hc0 := hc.mono hs
              rw [hv V m0 mf hc, hc0.val_node' hnh (by simp [hoph]),
                hc0.val_node' hnl (by simp [hopl]), Node.sem_extract hoph, Node.sem_extract hopl,
                ← ha, ← haw]
              exact (cat_ex _ hhw hlw hle h2).symm
            · exact concat_node h
          · rename_i hoph hopl
            split at h
            · rename_i hcc
              simp only [beq_iff_eq] at hcc
              rcases h1 : d.concatF fuel hw w nh.a nl.a with ⟨d1, x⟩
              rw [h1] at h; dsimp only at h
              rcases h2 : d1.concatF fuel hw w nh.b nl.b with ⟨d2, y⟩
              rw [h2] at h; dsimp only at h
              obtain ⟨hs1, hv1⟩ := ih h1
              obtain ⟨hs2, hv2⟩ := ih h2
              obtain ⟨hs3, hv3⟩ := ite_val h
              refine ⟨hs1.trans (hs2.trans hs3), fun V m0 mf hc => ?_⟩
              have hc2 := hc.mono hs3
              have hc1 := hc2.mono hs2
              have hc0 := hc1.mono hs1
              rw [hv3 V m0 mf hc, hc0.val_node' hnh (by simp [hoph]),
                hc0.val_node' hnl (by simp [hopl]), Node.sem_ite hoph, Node.sem_ite hopl, ← hcc]
              cases (nh.c.val V 1).getLsbD 0
              · simp only [Bool.cond_false]
                rw [hv2 V m0 mf hc2, Arg.val_setWidth_of_eq _ _ hhw, Arg.val_setWidth_of_eq _ _ hlw]
              · simp only [Bool.cond_true]
                rw [hv1 V m0 mf hc1, Arg.val_setWidth_of_eq _ _ hhw, Arg.val_setWidth_of_eq _ _ hlw]
            · exact concat_node h
          · exact concat_node h
        · exact concat_node h
      · exact concat_node h
    · exact concat_node h

theorem concat_val {hw w : Nat} {hi lo r : Arg} (h : d.concat hw w hi lo = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf →
      r.val V w = (hi.val V hw ++ lo.val V (w - hw)).setWidth w :=
  concatF_val 1024 h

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
  split at h
  rotate_left; · cases h
  rename_i i
  split at h
  rotate_left; · cases h
  rename_i n hn
  split at h
  rotate_left; · cases h
  rename_i hw
  obtain ⟨op, nw, aw, na, nb, nc⟩ := n
  simp only at hw h
  subst hw
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [(hc.mono hs).val_node hn (by nofun)]
    rfl
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [(hc.mono hs).val_node hn (by nofun)]
    exact BitVec.add_comm _ _
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [(hc.mono hs).val_node hn (by nofun)]
    simp only [Node.sem]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Arg.val]
    rw [Nat.add_mod_mod, Nat.add_comm]
  · cases h

theorem eqImm_val {w : Nat} {a r : Arg} {j : Nat} (h : d.eqImm w a j = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf → (holds V r ↔ a.val V w = BitVec.ofNat w j) := by
  unfold Dag.eqImm at h
  split at h
  · rename_i aw x hz
    unfold Dag.zextOf at hz
    split at hz
    rotate_left; · cases hz
    rename_i i
    split at hz
    rotate_left; · cases hz
    rename_i n hn
    split at hz
    rotate_left; · cases hz
    rename_i hzw
    obtain ⟨hop, hw, hlt⟩ := hzw
    simp only [Option.some.injEq, Prod.mk.injEq] at hz
    obtain ⟨rfl, rfl⟩ := hz
    subst hw
    have hval : ∀ V m0 mf, d'.Cons V m0 mf → d.Sub d' →
        ((Arg.node i).val V n.w).toNat = (n.a.val V n.aw).toNat := by
      intro V m0 mf hc hs
      rw [(hc.mono hs).val_node hn (by rw [hop]; nofun), Node.sem_zext hop, BitVec.toNat_setWidth]
      exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (n.a.val V n.aw).isLt
        (Nat.pow_le_pow_right (by omega) (by omega)))
    have hjw : ((BitVec.ofNat n.w j : BitVec n.w)).toNat = j % 2 ^ n.w := BitVec.toNat_ofNat _ _
    split at h
    · rename_i hj
      obtain ⟨hs, hv⟩ := cmp_val (by simp) h
      refine ⟨hs, fun V m0 mf hc => ?_⟩
      have key : holds V r ↔ n.a.val V n.aw = (Arg.imm (j % 2 ^ n.w)).val V n.aw := by
        simp only [holds, hv V m0 mf hc, Node.sem]; simp
      have hc' : ((Arg.imm (j % 2 ^ n.w)).val V n.aw).toNat = j % 2 ^ n.w := by
        rw [Arg.val, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj]
      rw [key]
      constructor
      · intro he
        apply BitVec.eq_of_toNat_eq
        rw [hval V m0 mf hc hs, hjw, he, hc']
      · intro he
        apply BitVec.eq_of_toNat_eq
        have := congrArg BitVec.toNat he
        rw [hval V m0 mf hc hs, hjw] at this
        rw [this, hc']
    · rename_i hj
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨Dag.Sub.refl _, fun V m0 mf hc => ⟨fun hh => by simp [holds, Arg.val] at hh, ?_⟩⟩
      intro he
      have := congrArg BitVec.toNat he
      rw [hval V m0 mf hc (Dag.Sub.refl _), hjw] at this
      have := (n.a.val V n.aw).isLt
      omega
  · obtain ⟨hs, hv⟩ := cmp_val (by simp) h
    refine ⟨hs, fun V m0 mf hc => ?_⟩
    simp only [holds, hv V m0 mf hc, Node.sem]
    simp [Arg.val]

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

theorem opaque_val {o : Opq} {a b c r : Arg} (h : d.opaque o a b c = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf →
      (r.val V o.width).toNat = (o.evalA V a b c).toNat % 2 ^ o.width := by
  have hnew : ∀ {d' r}, Dag.opaque.newOpaque d o a b c = (d', r) →
      d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf →
        (r.val V o.width).toNat = (o.evalA V a b c).toNat % 2 ^ o.width := by
    intro d' r h
    simp only [Dag.opaque.newOpaque, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hn : (d.nodes.push { op := .var, w := o.width, a, b, c })[d.nodes.size]? =
        some { op := .var, w := o.width, a, b, c } := Array.getElem?_push_size
    refine ⟨Dag.sub_push rfl (fun _ _ => rfl) (fun _ _ => rfl)
      (fun k hk => get?_insert_ne _ (Nat.ne_of_lt hk)), fun V m0 mf hc => ?_⟩
    rw [hc.toNat_node hn rfl]
    exact (hc.at hn).2.2.2.2 o (by simp)
  unfold Dag.opaque at h
  split at h
  · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    refine ⟨Dag.Sub.refl _, fun V _ _ _ => ?_⟩
    simp only [Arg.val_imm, BitVec.toNat_ofNat, Nat.mod_mod]
    rfl
  · split at h
    · split at h
      · rename_i heq
        simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        simp only [Bool.and_eq_true, beq_iff_eq] at heq
        refine ⟨Dag.Sub.refl _, fun V m0 mf hc => ?_⟩
        rw [hc.toNat_node heq.2 rfl]
        exact (hc.at heq.2).2.2.2.2 o heq.1
      · exact hnew h
    · exact hnew h

theorem inputByte_val {l : Loc} {r : Arg} (h : d.inputByte l = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf → (r.val V 8).toNat = (m0 l).toNat := by
  have hnew : ∀ {d' r}, Dag.inputByte.newInput d l = (d', r) →
      d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf → (r.val V 8).toNat = (m0 l).toNat := by
    intro d' r h
    simp only [Dag.inputByte.newInput, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hn : (d.nodes.push { op := .var, w := 8 })[d.nodes.size]? = some { op := .var, w := 8 } :=
      Array.getElem?_push_size
    refine ⟨Dag.sub_push rfl (fun k hk => get?_insert_ne _ (Nat.ne_of_lt hk)) (fun _ _ => rfl)
      (fun _ _ => rfl), fun V m0 mf hc => ?_⟩
    rw [hc.toNat_node hn rfl]
    exact (hc.at hn).2.2.1 l (by simp)
  unfold Dag.inputByte at h
  split at h
  · split at h
    · rename_i heq
      simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      simp only [Bool.and_eq_true, beq_iff_eq] at heq
      refine ⟨Dag.Sub.refl _, fun V m0 mf hc => ?_⟩
      rw [hc.toNat_node heq.2 rfl]
      exact (hc.at heq.2).2.2.1 l heq.1
    · exact hnew h
  · exact hnew h

theorem outByte_val {l : Loc} {r : Arg} (h : d.outByte l = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf → (r.val V 8).toNat = (mf l).toNat := by
  have hnew : ∀ {d' r}, Dag.outByte.newOutput d l = (d', r) →
      d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf → (r.val V 8).toNat = (mf l).toNat := by
    intro d' r h
    simp only [Dag.outByte.newOutput, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hn : (d.nodes.push { op := .var, w := 8 })[d.nodes.size]? = some { op := .var, w := 8 } :=
      Array.getElem?_push_size
    refine ⟨Dag.sub_push rfl (fun _ _ => rfl) (fun k hk => get?_insert_ne _ (Nat.ne_of_lt hk))
      (fun _ _ => rfl), fun V m0 mf hc => ?_⟩
    rw [hc.toNat_node hn rfl]
    exact (hc.at hn).2.2.2.1 l (by simp)
  unfold Dag.outByte at h
  split at h
  · split at h
    · rename_i heq
      simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      simp only [Bool.and_eq_true, beq_iff_eq] at heq
      refine ⟨Dag.Sub.refl _, fun V m0 mf hc => ?_⟩
      rw [hc.toNat_node heq.2 rfl]
      exact (hc.at heq.2).2.2.2.1 l heq.1
    · exact hnew h
  · exact hnew h

end

end AIRLean.Prove
