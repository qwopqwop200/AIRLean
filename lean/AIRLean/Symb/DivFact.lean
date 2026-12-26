import AIRLean.Symb.DivFactDefs
import AIRLean.Symb.Simp
import AIRLean.Symb.ProofUtil

/-!
# Facts about quotients of products, added before bit-blasting

Proves soundness of `Prog.withDivFacts`, `Prog.addFact`, `Prog.addCeilFact`, and
`Prog.addCeilMulFact` (`Prog.holds_of_withDivFacts`, `Prog.holds_of_check_divFacts`).
-/

namespace AIRLean.Symb

theorem Arg.toNat_val (get : Nat → PBV) (w : Nat) (a : Arg) :
    (a.val get w).toNat = a.nat get % 2 ^ w := by
  cases a <;> simp [Arg.val, Arg.nat, BitVec.toNat_setWidth, BitVec.toNat_ofNat]

theorem mod_two_pow_le {n k w : Nat} (h : k ≤ w) : n % 2 ^ k ≤ n % 2 ^ w :=
  ProofUtil.nat_mod_two_pow_le h

theorem Prog.mulOf_ok (p : Prog) (hwf : p.wf = true) (env : Nat → Nat) {i w : Nat}
    {a b : Arg} (h : p.mulOf i w = some (a, b)) :
    (getA (p.vals env) i).bv.toNat ≤
      (a.val (getA (p.vals env)) w).toNat * (b.val (getA (p.vals env)) w).toNat := by
  unfold Prog.mulOf at h
  cases hn : p.nodes[i]? with
  | none => simp [hn] at h
  | some n =>
    simp only [hn] at h
    split at h
    · rename_i hc; obtain ⟨hop, hw⟩ := hc; cases h
      obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.mp hn
      rw [p.vals_eq hwf env i hi]
      simp only [Node.sem, hop, BitVec.toNat_mul, Arg.toNat_val]
      exact Nat.le_trans (Nat.mod_le _ _) (Nat.mul_le_mul (mod_two_pow_le hw) (mod_two_pow_le hw))
    · cases h

private theorem Prog.mulFactorsOf_ok (p : Prog) (hwf : p.wf = true) (env : Nat → Nat)
    {d : Arg} {w : Nat} {a b : Arg} (h : p.mulFactorsOf d w = some (a, b)) :
    (d.val (getA (p.vals env)) w).toNat ≤
      (a.val (getA (p.vals env)) w).toNat * (b.val (getA (p.vals env)) w).toNat := by
  unfold Prog.mulFactorsOf at h
  cases d with
  | imm _ => cases h
  | node i =>
    cases hn : p.nodes[i]? with
    | none => simp [hn] at h
    | some n =>
      simp only [hn] at h; obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.mp hn
      rw [Arg.toNat_val]; simp only [Arg.nat]
      refine Nat.le_trans (Nat.mod_le _ _) ?_
      split at h
      · rename_i hz
        cases hna : p.nodes[i].a with
        | imm _ => rw [hna] at h; cases h
        | node j =>
          rw [hna] at h; rw [p.vals_eq hwf env i hi]
          simp only [Node.sem, hz, hna, BitVec.toNat_setWidth, Arg.val]
          exact Nat.le_trans (Nat.mod_le _ _) (Nat.le_trans (Nat.mod_le _ _) (p.mulOf_ok hwf env h))
      · exact p.mulOf_ok hwf env h

theorem Prog.factors_ok (p : Prog) (hwf : p.wf = true) (env : Nat → Nat) {k : Nat}
    {a b : Arg} (h : p.factors k = some (a, b)) :
    ∃ hk : k < p.nodes.size, p.nodes[k].op = .udiv ∧
      (p.nodes[k].a.val (getA (p.vals env)) p.nodes[k].w).toNat ≤
        (a.val (getA (p.vals env)) p.nodes[k].w).toNat * (b.val (getA (p.vals env)) p.nodes[k].w).toNat := by
  unfold Prog.factors at h
  cases hd : p.nodes[k]? with
  | none => simp [hd] at h
  | some d =>
    simp only [hd] at h; obtain ⟨hk, rfl⟩ := Array.getElem?_eq_some_iff.mp hd
    split at h <;> try cases h
    exact ⟨hk, ‹_›, p.mulFactorsOf_ok hwf env h⟩

/-! ## Soundness -/

theorem run_append (env : Nat → Nat) (ns ms : List Node) (acc : Array PBV) :
    run env (ns ++ ms) acc = run env ms (run env ns acc) := ProofUtil.run_append env ns ms acc

theorem Prog.wf_append (p : Prog) (ns : Array Node) (g : Arg) (hwf : p.wf = true)
    (hns : ∀ t (ht : t < ns.size), ns[t].a.before (p.nodes.size + t) = true ∧
      ns[t].b.before (p.nodes.size + t) = true ∧ ns[t].c.before (p.nodes.size + t) = true ∧
      ns[t].shapeOK = true)
    (hg : g.before (p.nodes.size + ns.size) = true) :
    ({ nodes := p.nodes ++ ns, goal := g } : Prog).wf = true := ProofUtil.prog_wf_append hwf ns g hns hg

theorem Prog.vals_append (p : Prog) (ns : Array Node) (g : Arg) (env : Nat → Nat) (i : Nat)
    (hi : i < p.nodes.size) :
    getA (({ nodes := p.nodes ++ ns, goal := g } : Prog).vals env) i = getA (p.vals env) i :=
  ProofUtil.prog_vals_append p ns g env hi

def Prog.DivOf (p : Prog) (k : Nat) (x y : Arg) : Prop :=
  ∀ env, ∃ hk : k < p.nodes.size, p.nodes[k].op = .udiv ∧
    (p.nodes[k].a.val (getA (p.vals env)) p.nodes[k].w).toNat ≤
      (x.val (getA (p.vals env)) p.nodes[k].w).toNat * (y.val (getA (p.vals env)) p.nodes[k].w).toNat

theorem div_lt_of_lt {x y m : Nat} (hx : x < m) (hy : 0 < y) : x * y / m < y := by
  rw [Nat.div_lt_iff_lt_mul (by omega), Nat.mul_comm y m]; exact Nat.mul_lt_mul_of_pos_right hx hy

theorem divFactNodes_size (N k w ax ay am : Nat) (x y m g : Arg) :
    (divFactNodes N k w ax ay am x y m g).size = 9 := rfl

theorem getElem_append_add {α : Type} (xs ys : Array α) (t : Nat)
    (h1 : xs.size + t < (xs ++ ys).size) (h2 : t < ys.size) : (xs ++ ys)[xs.size + t] = ys[t] :=
  ProofUtil.array_getElem_append_add xs ys t h1 h2

theorem Arg.before_node (i k : Nat) : (Arg.node i).before k = decide (i < k) := rfl

theorem Arg.val_node (get : Nat → PBV) (i w : Nat) :
    (Arg.node i).val get w = (get i).bv.setWidth w := rfl

theorem Prog.nat_mod_widthOf (p : Prog) (hwf : p.wf = true) (env : Nat → Nat) (w : Nat)
    (a : Arg) : a.nat (getA (p.vals env)) % 2 ^ p.widthOf w a % 2 ^ w =
      a.nat (getA (p.vals env)) % 2 ^ w := by
  cases a with
  | imm _ => simp [Prog.widthOf, Arg.nat]
  | node i =>
    simp only [Prog.widthOf, Arg.nat]
    by_cases hi : i < p.nodes.size
    · rw [Array.getElem?_eq_getElem hi]; simp only [Option.map_some, Option.getD_some]
      have h1 := (getA (p.vals env) i).bv.isLt
      have h2 : 2 ^ (getA (p.vals env) i).w = 2 ^ p.nodes[i].w := by rw [p.width_eq hwf env i hi]
      rw [Nat.mod_eq_of_lt (by omega : (getA (p.vals env) i).bv.toNat < 2 ^ p.nodes[i].w)]
    · rw [Array.getElem?_eq_none (by omega)]; simp

theorem Prog.factProg_node (p : Prog) (k : Nat) (hk : k < p.nodes.size) (x y : Arg) (t : Nat)
    (h1 : p.nodes.size + t < (p.factProg k hk x y).nodes.size) (ht : t < 9) :
    (p.factProg k hk x y).nodes[p.nodes.size + t] =
      (divFactNodes p.nodes.size k p.nodes[k].w (p.widthOf p.nodes[k].w x)
        (p.widthOf p.nodes[k].w y) (p.widthOf p.nodes[k].w p.nodes[k].b) x y p.nodes[k].b
        p.goal)[t]'(by rw [divFactNodes_size]; exact ht) :=
  getElem_append_add _ _ _ h1 _

/-! ### Shared 3-conjunct guard fact combinator -/

private theorem Prog.zext_append_toNat (p : Prog) (ns : Array Node) (g : Arg) (hwf : p.wf = true)
    (hqwf : ({ nodes := p.nodes ++ ns, goal := g } : Prog).wf = true) (env : Nat → Nat)
    {t w : Nat} {z : Arg} (ht : t < ns.size) (hzb : z.before p.nodes.size = true)
    (hn : ns[t] = { op := .zext, w, aw := p.widthOf w z, a := z }) :
    ((getA (({ nodes := p.nodes ++ ns, goal := g } : Prog).vals env) (p.nodes.size + t)).bv.setWidth w).toNat =
      z.nat (getA (p.vals env)) % 2 ^ w := by
  let q : Prog := { nodes := p.nodes ++ ns, goal := g }
  have hold : z.val (getA (q.vals env)) (p.widthOf w z) = z.val (getA (p.vals env)) (p.widthOf w z) :=
    ProofUtil.arg_val_congr_before hzb fun j hj => p.vals_append ns g env j hj
  rw [q.vals_eq hqwf env (p.nodes.size + t) (by simp only [q, Array.size_append]; omega),
    getElem_append_add p.nodes ns t (by simp only [Array.size_append]; omega) ht, hn]
  simp only [Node.sem, BitVec.toNat_setWidth, hold, Arg.toNat_val, Nat.mod_mod]
  exact p.nat_mod_widthOf hwf env w z

private theorem Prog.udiv_node_toNat (p : Prog) (hwf : p.wf = true) (env : Nat → Nat)
    {k : Nat} (hk : k < p.nodes.size) (hop : p.nodes[k].op = .udiv)
    (hMpos : 0 < p.nodes[k].b.nat (getA (p.vals env)) % 2 ^ p.nodes[k].w) :
    ((getA (p.vals env) k).bv.setWidth p.nodes[k].w).toNat =
      (p.nodes[k].a.nat (getA (p.vals env)) % 2 ^ p.nodes[k].w /
        (p.nodes[k].b.nat (getA (p.vals env)) % 2 ^ p.nodes[k].w)) % 2 ^ p.nodes[k].w := by
  have hM : p.nodes[k].b.val (getA (p.vals env)) p.nodes[k].w ≠ 0 := by
    intro hz; have := Arg.toNat_val (getA (p.vals env)) p.nodes[k].w p.nodes[k].b
    rw [hz] at this; simp at this; omega
  rw [BitVec.toNat_setWidth, p.vals_eq hwf env k hk]
  simp only [Node.sem, hop, BitVec.smtUDiv, hM, ite_false, BitVec.udiv_eq, BitVec.toNat_udiv, Arg.toNat_val]

private theorem Prog.guard3Prog_sound (p : Prog) (hwf : p.wf = true)
    (hg : p.goal.before p.nodes.size = true) (pre : Array Node) (c0 c1 c2 : Node)
    (hpre : ∀ t (ht : t < pre.size),
      pre[t].a.before (p.nodes.size + t) = true ∧ pre[t].b.before (p.nodes.size + t) = true ∧
      pre[t].c.before (p.nodes.size + t) = true ∧ pre[t].shapeOK = true)
    (hc0 : c0.a.before (p.nodes.size + pre.size) = true ∧ c0.b.before (p.nodes.size + pre.size) = true ∧
      c0.c.before (p.nodes.size + pre.size) = true ∧ c0.shapeOK = true)
    (hc1 : c1.a.before (p.nodes.size + (pre.size + 1)) = true ∧ c1.b.before (p.nodes.size + (pre.size + 1)) = true ∧
      c1.c.before (p.nodes.size + (pre.size + 1)) = true ∧ c1.shapeOK = true)
    (hc2 : c2.a.before (p.nodes.size + (pre.size + 2)) = true ∧ c2.b.before (p.nodes.size + (pre.size + 2)) = true ∧
      c2.c.before (p.nodes.size + (pre.size + 2)) = true ∧ c2.shapeOK = true)
    (hcontra : ∀ (env : Nat → Nat) (getQ : Nat → PBV),
      (∀ i < p.nodes.size, getQ i = getA (p.vals env) i) →
      (∀ t (ht : t < pre.size) w z, z.before p.nodes.size = true →
        pre[t] = { op := .zext, w, aw := p.widthOf w z, a := z } →
        ((getQ (p.nodes.size + t)).bv.setWidth w).toNat = z.nat (getA (p.vals env)) % 2 ^ w) →
      (∀ t (ht : t < pre.size),
        getQ (p.nodes.size + t) = ⟨pre[t].sem (p.nodes.size + t) env getQ⟩) →
      ((c0.sem (p.nodes.size + pre.size) env getQ).setWidth 1).getLsbD 0 = true →
      ((c1.sem (p.nodes.size + (pre.size + 1)) env getQ).setWidth 1).getLsbD 0 = true →
      ((c2.sem (p.nodes.size + (pre.size + 2)) env getQ).setWidth 1).getLsbD 0 = true → False) :
    (p.guard3Prog pre c0 c1 c2).wf = true ∧ ∀ env, (p.guard3Prog pre c0 c1 c2).holds env → p.holds env := by
  let q := p.guard3Prog pre c0 c1 c2
  let ns := guard3Nodes p.nodes.size pre c0 c1 c2 p.goal
  have hns_sz : ns.size = pre.size + 6 := by simp [ns, guard3Nodes]
  have hqwf : q.wf = true := by
    apply Prog.wf_append p ns _ hwf
    · intro t ht
      by_cases htp : t < pre.size
      · rw [show ns[t] = pre[t] by simp [ns, guard3Nodes, Array.getElem_append_left htp]]; exact hpre t htp
      · have hidx : t - pre.size < 6 := by omega
        rw [show ns[t] = (#[c0, c1, c2,
            { op := .and, w := 1, a := .node (p.nodes.size + pre.size + 1), b := .node (p.nodes.size + pre.size + 2) },
            { op := .and, w := 1, a := .node (p.nodes.size + pre.size), b := .node (p.nodes.size + pre.size + 3) },
            { op := .or, w := 1, a := .node (p.nodes.size + pre.size + 4), b := p.goal }])[t - pre.size] by
          simp [ns, guard3Nodes, Array.getElem_append_right (by omega : pre.size ≤ t)]]
        match hsub : t - pre.size, hidx with
        | 0, _ => rw [show t = pre.size by omega]; exact hc0
        | 1, _ => rw [show t = pre.size + 1 by omega]; exact hc1
        | 2, _ => rw [show t = pre.size + 2 by omega]; exact hc2
        | 3, _ | 4, _ => exact ⟨by simp [Arg.before_node]; omega, by simp [Arg.before_node]; omega, rfl, rfl⟩
        | 5, _ => exact ⟨by simp [Arg.before_node]; omega, Arg.before_mono hg (by omega), rfl, rfl⟩
    · simp [Arg.before_node, hns_sz]
  refine ⟨hqwf, fun env hq => ?_⟩
  have hbit : ∀ t (ht : t < ns.size),
      ((getA (q.vals env) (p.nodes.size + t)).bv.setWidth 1).getLsbD 0 =
        ((ns[t].sem (p.nodes.size + t) env (getA (q.vals env))).setWidth 1).getLsbD 0 := fun t ht => by
    have hlt : p.nodes.size + t < q.nodes.size := by simp only [q, Prog.guard3Prog, Array.size_append]; exact Nat.add_lt_add_left ht _
    have hqn : q.nodes[p.nodes.size + t]'hlt = ns[t] := getElem_append_add p.nodes ns t hlt ht
    rw [q.vals_eq hqwf env (p.nodes.size + t) hlt, hqn]
  have htail : ∀ u (hu : u < 6), ns[pre.size + u]'(by omega) = (#[c0, c1, c2,
      { op := .and, w := 1, a := .node (p.nodes.size + pre.size + 1), b := .node (p.nodes.size + pre.size + 2) },
      { op := .and, w := 1, a := .node (p.nodes.size + pre.size), b := .node (p.nodes.size + pre.size + 3) },
      { op := .or, w := 1, a := .node (p.nodes.size + pre.size + 4), b := p.goal }])[u] := fun u _ => by
    simp [ns, guard3Nodes, Array.getElem_append_right (Nat.le_add_right pre.size u)]
  have hb := fun u (hu : u < 6) => by have := hbit (pre.size + u) (by omega); rwa [htail u hu] at this
  have b0 := hb 0 (by omega); have b1 := hb 1 (by omega); have b2 := hb 2 (by omega)
  have b3 := hb 3 (by omega); have b4 := hb 4 (by omega); have b5 := hb 5 (by omega)
  simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero] at b0 b1 b2 b3 b4 b5
  simp only [Node.sem, Arg.val_node, BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_or,
    Nat.zero_lt_one, decide_true, Bool.true_and] at b3 b4 b5
  have hgoalEq : p.goal.val (getA (q.vals env)) 1 = p.goal.val (getA (p.vals env)) 1 :=
    ProofUtil.arg_val_congr_before hg fun j hj => p.vals_append ns _ env j hj
  have hq' : ((getA (q.vals env) (p.nodes.size + (pre.size + 5))).bv.setWidth 1).getLsbD 0 = true := hq
  simp only [BitVec.getLsbD_setWidth, Nat.zero_lt_one, decide_true, Bool.true_and] at hq'
  rw [b5, Nat.add_assoc, b4, Nat.add_assoc, b3, Nat.add_assoc, Nat.add_assoc, hgoalEq] at hq'
  show (p.goal.val (getA (p.vals env)) 1).getLsbD 0 = true
  cases hG : (p.goal.val (getA (p.vals env)) 1).getLsbD 0
  · exfalso; rw [hG, Bool.or_false] at hq'; simp only [Bool.and_eq_true] at hq'
    obtain ⟨h0, h1, h2⟩ := hq'
    simp only [BitVec.getLsbD_setWidth, Nat.zero_lt_one, decide_true, Bool.true_and, Nat.add_zero] at b0 b1 b2
    exact hcontra env (getA (q.vals env)) (fun i hi => p.vals_append ns _ env i hi)
      (fun t ht w z hzb hn => p.zext_append_toNat ns _ hwf hqwf env (by omega) hzb
        (by simp [ns, guard3Nodes, Array.getElem_append_left ht, hn]))
      (fun t ht => by
        have hlt : t < ns.size := by omega
        have hlt' : p.nodes.size + t < q.nodes.size := by simp only [q, Prog.guard3Prog, Array.size_append]; exact Nat.add_lt_add_left hlt _
        have hqn : q.nodes[p.nodes.size + t]'hlt' = pre[t] :=
          (getElem_append_add p.nodes ns t hlt' hlt).trans (by simp [ns, guard3Nodes, Array.getElem_append_left ht])
        rw [q.vals_eq hqwf env (p.nodes.size + t) hlt', hqn])
      (by simp only [BitVec.getLsbD_setWidth, Nat.zero_lt_one, decide_true, Bool.true_and]; rw [← b0]; exact h0)
      (by simp only [BitVec.getLsbD_setWidth, Nat.zero_lt_one, decide_true, Bool.true_and]; rw [← b1]; exact h1)
      (by simp only [BitVec.getLsbD_setWidth, Nat.zero_lt_one, decide_true, Bool.true_and]; rw [← b2]; exact h2)
  · rfl

private theorem Prog.addFact3_sound (p : Prog) (k : Nat) (x y : Arg) (hwf : p.wf = true)
    (c0 c1 c2 : Nat → Nat → Nat → Node)
    (hc0 : ∀ N w, k < N → (c0 N k w).a.before (N + 3) = true ∧ (c0 N k w).b.before (N + 3) = true ∧
      (c0 N k w).c.before (N + 3) = true ∧ (c0 N k w).shapeOK = true)
    (hc1 : ∀ N w, k < N → (c1 N k w).a.before (N + 4) = true ∧ (c1 N k w).b.before (N + 4) = true ∧
      (c1 N k w).c.before (N + 4) = true ∧ (c1 N k w).shapeOK = true)
    (hc2 : ∀ N w, k < N → (c2 N k w).a.before (N + 5) = true ∧ (c2 N k w).b.before (N + 5) = true ∧
      (c2 N k w).c.before (N + 5) = true ∧ (c2 N k w).shapeOK = true)
    (hcontra : ∀ (hk : k < p.nodes.size) (env : Nat → Nat) (getQ : Nat → PBV),
      let w := p.nodes[k].w; let m := p.nodes[k].b; let N := p.nodes.size
      ((getQ N).bv.setWidth w).toNat = x.nat (getA (p.vals env)) % 2 ^ w →
      ((getQ (N + 1)).bv.setWidth w).toNat = y.nat (getA (p.vals env)) % 2 ^ w →
      ((getQ (N + 2)).bv.setWidth w).toNat = m.nat (getA (p.vals env)) % 2 ^ w →
      getQ k = getA (p.vals env) k →
      (((c0 N k w).sem (N + 3) env getQ).setWidth 1).getLsbD 0 = true →
      (((c1 N k w).sem (N + 4) env getQ).setWidth 1).getLsbD 0 = true →
      (((c2 N k w).sem (N + 5) env getQ).setWidth 1).getLsbD 0 = true → False) :
    let q := if h : k < p.nodes.size then
      if p.factArgsOK k h x y then
        let w := p.nodes[k].w; let m := p.nodes[k].b; let N := p.nodes.size
        p.guard3Prog (zext3 w (p.widthOf w x) (p.widthOf w y) (p.widthOf w m) x y m)
          (c0 N k w) (c1 N k w) (c2 N k w)
      else p else p
    q.wf = true ∧ ∀ env, q.holds env → p.holds env := by
  dsimp only
  split
  · rename_i hk
    split
    · rename_i hb; unfold Prog.factArgsOK at hb
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      obtain ⟨⟨⟨⟨⟨⟨hx, hy⟩, hm⟩, hg⟩, hwx⟩, hwy⟩, hwm⟩ := hb
      let w := p.nodes[k].w; let m := p.nodes[k].b
      let pre := zext3 w (p.widthOf w x) (p.widthOf w y) (p.widthOf w m) x y m
      refine p.guard3Prog_sound hwf hg pre _ _ _ (fun t ht => by
          simp only [pre, zext3, List.size_toArray, List.length_cons, List.length_nil] at ht
          match t, ht with
          | 0, _ => exact ⟨Arg.before_mono hx (by omega), rfl, rfl, by simp [pre, zext3, Node.shapeOK, w, hwx]⟩
          | 1, _ => exact ⟨Arg.before_mono hy (by omega), rfl, rfl, by simp [pre, zext3, Node.shapeOK, w, hwy]⟩
          | 2, _ => exact ⟨Arg.before_mono hm (by omega), rfl, rfl, by simp [pre, zext3, Node.shapeOK, w, m, hwm]⟩)
        (hc0 p.nodes.size w hk) (hc1 p.nodes.size w hk) (hc2 p.nodes.size w hk)
        (fun env getQ hvals hz _ h0 h1 h2 => ?_)
      have zx := hz 0 (by simp [pre, zext3]) w x hx rfl; simp only [Nat.add_zero] at zx
      exact hcontra hk env getQ zx (hz 1 (by simp [pre, zext3]) w y hy rfl) (hz 2 (by simp [pre, zext3]) w m hm rfl)
        (hvals k hk) h0 h1 h2
    · exact ⟨hwf, fun _ h => h⟩
  · exact ⟨hwf, fun _ h => h⟩

theorem Prog.addFact_sound (p : Prog) (k : Nat) (x y : Arg) (hwf : p.wf = true)
    (hd : p.DivOf k x y) :
    (p.addFact k x y).wf = true ∧ ∀ env, (p.addFact k x y).holds env → p.holds env := by
  refine p.addFact3_sound k x y hwf
    (fun N _ w => { op := .ult, w := 1, aw := w, a := .node N, b := .node (N + 2) })
    (fun N k w => { op := .ule, w := 1, aw := w, a := .node (N + 1), b := .node k })
    (fun N _ w => { op := .ult, w := 1, aw := w, a := .imm 0, b := .node (N + 1) })
    (fun _ _ _ => ⟨by simp [Arg.before_node], by simp [Arg.before_node], rfl, rfl⟩)
    (fun _ _ _ => ⟨by simp [Arg.before_node], by simp [Arg.before_node]; omega, rfl, rfl⟩)
    (fun _ _ _ => ⟨rfl, by simp [Arg.before_node], rfl, rfl⟩)
    (fun hk env getQ zx zy zm hk' h0 h1 h2 => ?_)
  obtain ⟨_, hop, hdiv⟩ := hd env
  simp only [Node.sem, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofBool, Nat.zero_lt_one, decide_true,
    Bool.true_and, BitVec.ult, BitVec.ule, decide_eq_true_eq] at h0 h1 h2
  simp only [Arg.val_node, Arg.val_imm, BitVec.toNat_ofNat, Nat.zero_mod] at h0 h1 h2
  rw [zx, zm] at h0; rw [zy, hk', p.udiv_node_toNat hwf env hk hop (by omega)] at h1; rw [zy] at h2
  simp only [Arg.toNat_val] at hdiv
  have := div_lt_of_lt h0 h2
  have := Nat.div_le_div_right (c := p.nodes[k].b.nat (getA (p.vals env)) % 2 ^ p.nodes[k].w) hdiv
  have := Nat.mod_le (p.nodes[k].a.nat (getA (p.vals env)) % 2 ^ p.nodes[k].w /
    (p.nodes[k].b.nat (getA (p.vals env)) % 2 ^ p.nodes[k].w)) (2 ^ p.nodes[k].w)
  omega

private theorem Prog.addSwapFact_sound {R : Prog → Nat → Arg → Arg → Prop}
    {find : Prog → Nat → Option (Arg × Arg)} {addF : Prog → Nat → Arg → Arg → Prog}
    (hfind : ∀ p k a b, p.wf = true → find p k = some (a, b) → R p k a b)
    (hsym : ∀ p k a b, R p k a b → R p k b a)
    (hadd : ∀ p k a b, p.wf = true → R p k a b →
      (addF p k a b).wf = true ∧ ∀ env, (addF p k a b).holds env → p.holds env)
    (p : Prog) (k : Nat) (swap : Bool) (hwf : p.wf = true) :
    let q := match find p k with | some (a, b) => if swap then addF p k b a else addF p k a b | none => p
    q.wf = true ∧ ∀ env, q.holds env → p.holds env := by
  dsimp only
  cases hf : find p k with
  | none => exact ⟨hwf, fun _ h => h⟩
  | some ab =>
    obtain ⟨a, b⟩ := ab; have hr := hfind p k a b hwf hf
    cases swap
    · exact hadd p k a b hwf hr
    · exact hadd p k b a hwf (hsym p k a b hr)

theorem Prog.addDivFact_sound (p : Prog) (k : Nat) (swap : Bool) (hwf : p.wf = true) :
    (p.addDivFact k swap).wf = true ∧ ∀ env, (p.addDivFact k swap).holds env → p.holds env :=
  Prog.addSwapFact_sound (R := Prog.DivOf) (find := Prog.factors) (addF := Prog.addFact)
    (fun p _ _ _ hwf hf env => p.factors_ok hwf env hf)
    (fun _ _ _ _ hd env => let ⟨hk, hop, h⟩ := hd env; ⟨hk, hop, Nat.mul_comm _ _ ▸ h⟩)
    (fun p k a b hwf hd => p.addFact_sound k a b hwf hd) p k swap hwf

/-! ## Ceil-division soundness -/

theorem ceilDiv_le_of_le {x y m : Nat} (hx : x ≤ m) (hm : 0 < m) : (x * y + (m - 1)) / m ≤ y := by
  have := Nat.mul_le_mul_right y hx
  have h1 : x * y + (m - 1) < (y + 1) * m := by rw [Nat.succ_mul, Nat.mul_comm y m]; omega
  have := (Nat.div_lt_iff_lt_mul hm).mpr h1; omega

theorem mul_lt_of_lt_ceilDiv {tg a m : Nat} (hm : 0 < m) (h : tg < (a + (m - 1)) / m) : tg * m < a := by
  have h1 : (tg + 1) * m ≤ (a + (m - 1)) / m * m := Nat.mul_le_mul_right m (by omega)
  have h2 : (a + (m - 1)) / m * m ≤ a + (m - 1) := Nat.div_mul_le_self _ _
  rw [Nat.succ_mul] at h1; omega

theorem Prog.isSubOneOf_ok (p : Prog) (hwf : p.wf = true) (env : Nat → Nat) {w : Nat}
    {m e : Arg} (h : p.isSubOneOf w m e = true)
    (hm : 0 < (m.val (getA (p.vals env)) w).toNat) :
    (e.val (getA (p.vals env)) w).toNat = (m.val (getA (p.vals env)) w).toNat - 1 := by
  unfold Prog.isSubOneOf at h
  cases e with
  | imm v =>
    cases m with
    | imm mv => simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h; simpa only [Arg.toNat_val, Arg.nat] using h.2
    | node _ => cases h
  | node i =>
    cases hn : p.nodes[i]? with
    | none => simp [hn] at h
    | some n =>
      simp only [hn, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
      obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.mp hn
      obtain ⟨hw, hcase⟩ := h
      rw [Arg.val_node, p.vals_eq hwf env i hi]
      have hlt := (m.val (getA (p.vals env)) w).isLt
      have hmodSub : ∀ s, s = ((m.val (getA (p.vals env)) w).toNat - 1) + 2 ^ w →
          s % 2 ^ w = (m.val (getA (p.vals env)) w).toNat - 1 := fun s hs => by
        rw [hs, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rcases hcase with (⟨⟨hop, ha⟩, hb⟩ | ⟨⟨hop, ha⟩, hb⟩) | ⟨⟨hop, hb⟩, ha⟩ <;>
        (simp only [Node.sem, hop, ha, hb]; rw [hw]
         simp only [BitVec.setWidth_eq, BitVec.toNat_sub, BitVec.toNat_add, Arg.val_imm, BitVec.toNat_ofNat]
         try rw [Nat.mod_eq_of_lt (show 1 < 2 ^ w by omega)]
         try rw [Nat.mod_eq_of_lt (show 2 ^ w - 1 < 2 ^ w by omega)]
         exact hmodSub _ (by omega))

theorem Prog.ceilDividend_ok (p : Prog) (hwf : p.wf = true) (env : Nat → Nat) {k : Nat}
    {a : Arg} (h : p.ceilDividend k = some a) :
    ∃ hk : k < p.nodes.size, p.nodes[k].op = .udiv ∧
      (0 < (p.nodes[k].b.val (getA (p.vals env)) p.nodes[k].w).toNat →
        (p.nodes[k].a.val (getA (p.vals env)) p.nodes[k].w).toNat ≤
          (a.val (getA (p.vals env)) p.nodes[k].w).toNat +
            ((p.nodes[k].b.val (getA (p.vals env)) p.nodes[k].w).toNat - 1)) := by
  unfold Prog.ceilDividend at h; simp only [bind, Option.bind] at h
  cases hd : p.nodes[k]? with
  | none => simp [hd] at h
  | some d =>
    simp only [hd] at h; obtain ⟨hk, rfl⟩ := Array.getElem?_eq_some_iff.mp hd
    split at h <;> try cases h
    rename_i hop
    cases hda : p.nodes[k].a with
    | imm _ => simp [hda] at h
    | node i =>
      simp only [hda] at h
      cases hn : p.nodes[i]? with
      | none => simp [hn] at h
      | some n =>
        simp only [hn] at h; obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.mp hn
        split at h <;> try cases h
        rename_i hand; simp only [Bool.and_eq_true, beq_iff_eq] at hand; obtain ⟨hnop, hnw⟩ := hand
        refine ⟨hk, hop, fun hm => ?_⟩
        rw [hda, Arg.val_node, p.vals_eq hwf env i hi]
        simp only [Node.sem, hnop]; rw [hnw]; simp only [BitVec.setWidth_eq, BitVec.toNat_add]
        split at h
        · rename_i hsub; cases h; rw [p.isSubOneOf_ok hwf env hsub hm]; exact Nat.mod_le _ _
        · split at h
          · rename_i hsub; cases h; rw [p.isSubOneOf_ok hwf env hsub hm, Nat.add_comm]; exact Nat.mod_le _ _
          · cases h

theorem Prog.ceilFactors_ok (p : Prog) (hwf : p.wf = true) (env : Nat → Nat) {k : Nat}
    {x y : Arg} (h : p.ceilFactors k = some (x, y)) :
    ∃ hk : k < p.nodes.size, p.nodes[k].op = .udiv ∧
      (0 < (p.nodes[k].b.val (getA (p.vals env)) p.nodes[k].w).toNat →
        (p.nodes[k].a.val (getA (p.vals env)) p.nodes[k].w).toNat ≤
          (x.val (getA (p.vals env)) p.nodes[k].w).toNat *
            (y.val (getA (p.vals env)) p.nodes[k].w).toNat +
            ((p.nodes[k].b.val (getA (p.vals env)) p.nodes[k].w).toNat - 1)) := by
  unfold Prog.ceilFactors at h; simp only [bind, Option.bind] at h
  cases hd : p.nodes[k]? with
  | none => simp [hd] at h
  | some d =>
    cases hcd : p.ceilDividend k with
    | none => simp [hd, hcd] at h
    | some a =>
      simp only [hd, hcd] at h
      obtain ⟨hk, hop, hdiv⟩ := p.ceilDividend_ok hwf env hcd
      rw [Array.getElem?_eq_getElem hk] at hd; cases hd
      exact ⟨hk, hop, fun hm => Nat.le_trans (hdiv hm) (Nat.add_le_add_right (p.mulFactorsOf_ok hwf env h) _)⟩

def Prog.CeilDivOf (p : Prog) (k : Nat) (x y : Arg) : Prop :=
  ∀ env, ∃ hk : k < p.nodes.size, p.nodes[k].op = .udiv ∧
    (0 < (p.nodes[k].b.val (getA (p.vals env)) p.nodes[k].w).toNat →
      (p.nodes[k].a.val (getA (p.vals env)) p.nodes[k].w).toNat ≤
        (x.val (getA (p.vals env)) p.nodes[k].w).toNat * (y.val (getA (p.vals env)) p.nodes[k].w).toNat +
          ((p.nodes[k].b.val (getA (p.vals env)) p.nodes[k].w).toNat - 1))

theorem ceilFactNodes_size (N k w ax ay am : Nat) (x y m g : Arg) :
    (ceilFactNodes N k w ax ay am x y m g).size = 9 := rfl

theorem Prog.ceilFactProg_node (p : Prog) (k : Nat) (hk : k < p.nodes.size) (x y : Arg) (t : Nat)
    (h1 : p.nodes.size + t < (p.ceilFactProg k hk x y).nodes.size) (ht : t < 9) :
    (p.ceilFactProg k hk x y).nodes[p.nodes.size + t] =
      (ceilFactNodes p.nodes.size k p.nodes[k].w (p.widthOf p.nodes[k].w x)
        (p.widthOf p.nodes[k].w y) (p.widthOf p.nodes[k].w p.nodes[k].b) x y p.nodes[k].b
        p.goal)[t]'(by rw [ceilFactNodes_size]; exact ht) :=
  getElem_append_add _ _ _ h1 _

theorem Prog.addCeilFact_sound (p : Prog) (k : Nat) (x y : Arg) (hwf : p.wf = true)
    (hd : p.CeilDivOf k x y) :
    (p.addCeilFact k x y).wf = true ∧ ∀ env, (p.addCeilFact k x y).holds env → p.holds env := by
  refine p.addFact3_sound k x y hwf
    (fun N _ w => { op := .ule, w := 1, aw := w, a := .node N, b := .node (N + 2) })
    (fun N k w => { op := .ult, w := 1, aw := w, a := .node (N + 1), b := .node k })
    (fun N _ w => { op := .ult, w := 1, aw := w, a := .imm 0, b := .node (N + 2) })
    (fun _ _ _ => ⟨by simp [Arg.before_node], by simp [Arg.before_node], rfl, rfl⟩)
    (fun _ _ _ => ⟨by simp [Arg.before_node], by simp [Arg.before_node]; omega, rfl, rfl⟩)
    (fun _ _ _ => ⟨rfl, by simp [Arg.before_node], rfl, rfl⟩)
    (fun hk env getQ zx zy zm hk' h0 h1 h2 => ?_)
  obtain ⟨_, hop, hdiv⟩ := hd env
  simp only [Node.sem, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofBool, Nat.zero_lt_one, decide_true,
    Bool.true_and, BitVec.ult, BitVec.ule, decide_eq_true_eq] at h0 h1 h2
  simp only [Arg.val_node, Arg.val_imm, BitVec.toNat_ofNat, Nat.zero_mod] at h0 h1 h2
  rw [zx, zm] at h0; rw [zm] at h2; rw [zy, hk', p.udiv_node_toNat hwf env hk hop h2] at h1
  have hdiv' := hdiv (by rw [Arg.toNat_val]; exact h2); simp only [Arg.toNat_val] at hdiv'
  have := ceilDiv_le_of_le (y := y.nat (getA (p.vals env)) % 2 ^ p.nodes[k].w) h0 h2
  have := Nat.div_le_div_right (c := p.nodes[k].b.nat (getA (p.vals env)) % 2 ^ p.nodes[k].w) hdiv'
  have := Nat.mod_le (p.nodes[k].a.nat (getA (p.vals env)) % 2 ^ p.nodes[k].w /
    (p.nodes[k].b.nat (getA (p.vals env)) % 2 ^ p.nodes[k].w)) (2 ^ p.nodes[k].w)
  omega

theorem Prog.addCeilDivFact_sound (p : Prog) (k : Nat) (swap : Bool) (hwf : p.wf = true) :
    (p.addCeilDivFact k swap).wf = true ∧ ∀ env, (p.addCeilDivFact k swap).holds env → p.holds env :=
  Prog.addSwapFact_sound (R := Prog.CeilDivOf) (find := Prog.ceilFactors) (addF := Prog.addCeilFact)
    (fun p _ _ _ hwf hf env => p.ceilFactors_ok hwf env hf)
    (fun _ _ _ _ hd env => let ⟨hk, hop, h⟩ := hd env; ⟨hk, hop, fun hm => Nat.mul_comm _ _ ▸ h hm⟩)
    (fun p k a b hwf hd => p.addCeilFact_sound k a b hwf hd) p k swap hwf

theorem ceilMulFactNodes_size (N k j w atg aa am : Nat) (tg a m g : Arg) :
    (ceilMulFactNodes N k j w atg aa am tg a m g).size = 10 := rfl

theorem Prog.ceilMulFactProg_node (p : Prog) (k j : Nat) (hk : k < p.nodes.size) (tg a : Arg)
    (t : Nat) (h1 : p.nodes.size + t < (p.ceilMulFactProg k j hk tg a).nodes.size) (ht : t < 10) :
    (p.ceilMulFactProg k j hk tg a).nodes[p.nodes.size + t] =
      (ceilMulFactNodes p.nodes.size k j p.nodes[k].w (p.widthOf p.nodes[k].w tg)
        (p.widthOf p.nodes[k].w a) (p.widthOf p.nodes[k].w p.nodes[k].b) tg a p.nodes[k].b
        p.goal)[t]'(by rw [ceilMulFactNodes_size]; exact ht) :=
  getElem_append_add _ _ _ h1 _

theorem Prog.mulByFactor_ok (p : Prog) (hwf : p.wf = true) (env : Nat → Nat) {j w : Nat}
    {m tg : Arg} (h : p.mulByFactor j w m = some tg) :
    ∃ hj : j < p.nodes.size, p.nodes[j].w = w ∧
      (getA (p.vals env) j).bv.toNat ≤
        (tg.val (getA (p.vals env)) w).toNat * (m.val (getA (p.vals env)) w).toNat := by
  unfold Prog.mulByFactor at h
  cases hn : p.nodes[j]? with
  | none => simp [hn] at h
  | some n =>
    simp only [hn] at h; obtain ⟨hj, rfl⟩ := Array.getElem?_eq_some_iff.mp hn
    split at h <;> try cases h
    rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; obtain ⟨hop, hw⟩ := hc
    refine ⟨hj, hw, ?_⟩
    rw [p.vals_eq hwf env j hj]; simp only [Node.sem, hop, BitVec.toNat_mul]; rw [hw]
    split at h
    · rename_i hb; cases h; rw [beq_iff_eq.mp hb]; exact Nat.mod_le _ _
    · split at h
      · rename_i ha; cases h; rw [beq_iff_eq.mp ha, Nat.mul_comm]; exact Nat.mod_le _ _
      · cases h

theorem Prog.addCeilMulFact_sound (p : Prog) (k j : Nat) (tg a : Arg) (hwf : p.wf = true)
    (hcd : p.ceilDividend k = some a)
    (hmul : ∀ env, ∃ hj : j < p.nodes.size, p.nodes[j].w = p.nodes[k]?.elim 0 (·.w) ∧
      (getA (p.vals env) j).bv.toNat ≤
        (tg.val (getA (p.vals env)) (p.nodes[k]?.elim 0 (·.w))).toNat *
          (p.nodes[k]?.elim (.imm 0) (·.b) |>.val (getA (p.vals env)) (p.nodes[k]?.elim 0 (·.w))).toNat) :
    (p.addCeilMulFact k j tg a).wf = true ∧
      ∀ env, (p.addCeilMulFact k j tg a).holds env → p.holds env := by
  unfold Prog.addCeilMulFact
  split
  · rename_i hk
    split
    · rename_i hb; unfold Prog.factArgsOK at hb
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb
      obtain ⟨⟨hj, _⟩, ⟨⟨⟨⟨⟨⟨htg, ha⟩, hm⟩, hg⟩, hwtg⟩, hwa⟩, hwm⟩⟩ := hb
      let w := p.nodes[k].w; let m := p.nodes[k].b
      let pre := (zext3 w (p.widthOf w tg) (p.widthOf w a) (p.widthOf w m) tg a m).push
        { op := .zext, w, aw := w, a := .node j }
      unfold Prog.ceilMulFactProg
      refine p.guard3Prog_sound hwf hg pre _ _ _ (fun t ht => by
          have hpsz : pre.size = 4 := rfl
          rw [hpsz] at ht
          match t, ht with
          | 0, _ => exact ⟨Arg.before_mono htg (by omega), rfl, rfl, by simp [pre, zext3, Node.shapeOK, w, hwtg]⟩
          | 1, _ => exact ⟨Arg.before_mono ha (by omega), rfl, rfl, by simp [pre, zext3, Node.shapeOK, w, hwa]⟩
          | 2, _ => exact ⟨Arg.before_mono hm (by omega), rfl, rfl, by simp [pre, zext3, Node.shapeOK, w, m, hwm]⟩
          | 3, _ => exact ⟨by simp [pre, zext3, Arg.before_node]; omega, rfl, rfl, by simp [pre, zext3, Node.shapeOK]⟩)
        ⟨by simp [pre, zext3, Arg.before_node], by simp [pre, zext3, Arg.before_node]; omega, rfl, rfl⟩
        ⟨by simp [pre, zext3, Arg.before_node], by simp [pre, zext3, Arg.before_node], rfl, rfl⟩
        ⟨rfl, by simp [pre, zext3, Arg.before_node], rfl, rfl⟩ (fun env getQ hvals hz hpre_val h0 h1 h2 => ?_)
      obtain ⟨_, hop, hdiv⟩ := p.ceilDividend_ok hwf env hcd
      obtain ⟨_, _, hjmul⟩ := hmul env
      rw [Array.getElem?_eq_getElem hk] at hjmul; simp only [Option.elim_some] at hjmul
      have ztg := hz 0 (by simp [pre, zext3]) p.nodes[k].w tg htg rfl; simp only [Nat.add_zero] at ztg
      have za := hz 1 (by simp [pre, zext3]) p.nodes[k].w a ha rfl
      have zm := hz 2 (by simp [pre, zext3]) p.nodes[k].w p.nodes[k].b hm rfl
      have zj : ((getQ (p.nodes.size + 3)).bv.setWidth p.nodes[k].w).toNat = (getA (p.vals env) j).bv.toNat % 2 ^ p.nodes[k].w := by
        rw [hpre_val 3 (by simp [pre, zext3])]
        have hp3 : pre[3]'(by simp [pre, zext3]) = { op := .zext, w := p.nodes[k].w, aw := p.nodes[k].w, a := .node j } := by
          simp [pre, zext3, w]
        rw [hp3]
        simp only [Node.sem, Arg.val_node, BitVec.toNat_setWidth, Nat.mod_mod]
        rw [hvals j hj]
      have hk' := hvals k hk
      simp only [Node.sem, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofBool, Nat.zero_lt_one, decide_true,
        Bool.true_and, BitVec.ult, BitVec.ule, decide_eq_true_eq] at h0 h1 h2
      simp only [Arg.val_node, Arg.val_imm, BitVec.toNat_ofNat, Nat.zero_mod] at h0 h1 h2
      rw [zm] at h2; rw [ztg, hk', p.udiv_node_toNat hwf env hk hop h2] at h0; rw [za, zj] at h1
      have hdiv' := hdiv (by rw [Arg.toNat_val]; exact h2); simp only [Arg.toNat_val] at hdiv' hjmul
      have := Nat.div_le_div_right (c := p.nodes[k].b.nat (getA (p.vals env)) % 2 ^ p.nodes[k].w) hdiv'
      have := Nat.mod_le (p.nodes[k].a.nat (getA (p.vals env)) % 2 ^ p.nodes[k].w / (p.nodes[k].b.nat (getA (p.vals env)) % 2 ^ p.nodes[k].w)) (2 ^ p.nodes[k].w)
      have := mul_lt_of_lt_ceilDiv h2 (show tg.nat (getA (p.vals env)) % 2 ^ p.nodes[k].w <
        (a.nat (getA (p.vals env)) % 2 ^ p.nodes[k].w + (p.nodes[k].b.nat (getA (p.vals env)) % 2 ^ p.nodes[k].w - 1)) /
          (p.nodes[k].b.nat (getA (p.vals env)) % 2 ^ p.nodes[k].w) by omega)
      have := Nat.mod_le (getA (p.vals env) j).bv.toNat (2 ^ p.nodes[k].w)
      omega
    · exact ⟨hwf, fun _ h => h⟩
  · exact ⟨hwf, fun _ h => h⟩

private theorem Prog.isSubOneOf_congr {q q' : Prog} (hpres : ∀ i < q.nodes.size, q'.nodes[i]? = q.nodes[i]?)
    {w : Nat} {m e : Arg} (he : e.before q.nodes.size = true) : q'.isSubOneOf w m e = q.isSubOneOf w m e := by
  unfold Prog.isSubOneOf; cases e with
  | imm _ => rfl
  | node r => dsimp only; rw [hpres r (ProofUtil.arg_before_node_iff.mp he)]

private theorem Prog.ceilDividend_congr {q q' : Prog} (hq : q.wf = true)
    (hpres : ∀ i < q.nodes.size, q'.nodes[i]? = q.nodes[i]?) {k : Nat} {a : Arg}
    (hcd : q.ceilDividend k = some a) : q'.ceilDividend k = some a := by
  unfold Prog.ceilDividend at hcd ⊢; simp only [bind, Option.bind] at hcd ⊢
  cases hd : q.nodes[k]? with
  | none => simp [hd] at hcd
  | some d =>
    obtain ⟨hk, _⟩ := Array.getElem?_eq_some_iff.mp hd
    rw [hpres k hk, hd]; simp only [hd] at hcd
    split at hcd <;> try cases hcd
    rename_i hop; simp only [hop, ↓reduceIte]
    cases hda : d.a with
    | imm _ => simp [hda] at hcd
    | node i =>
      simp only [hda] at hcd ⊢
      cases hni : q.nodes[i]? with
      | none => simp [hni] at hcd
      | some n =>
        obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.mp hni
        rw [hpres i hi, hni]; simp only [hni] at hcd
        split at hcd <;> try cases hcd
        rename_i hand; simp only [hand, ↓reduceIte]
        obtain ⟨ha, hb, _, _⟩ := q.wf_node hq i hi
        rw [Prog.isSubOneOf_congr hpres (Arg.before_mono hb (by omega)),
            Prog.isSubOneOf_congr hpres (Arg.before_mono ha (by omega))]
        exact hcd

theorem Prog.addCeilMulFactsFor_sound (p : Prog) (k lim : Nat) (hwf : p.wf = true) :
    (p.addCeilMulFactsFor k lim).wf = true ∧ ∀ env, (p.addCeilMulFactsFor k lim).holds env → p.holds env := by
  unfold Prog.addCeilMulFactsFor
  cases hcd : p.ceilDividend k with
  | none => exact ⟨hwf, fun _ h => h⟩
  | some a =>
    cases hd : p.nodes[k]? with
    | none => exact ⟨hwf, fun _ h => h⟩
    | some d =>
      dsimp only
      let step := fun (q : Prog) (j : Nat) => match q.mulByFactor j d.w d.b with
        | some tg => q.addCeilMulFact k j tg a | none => q
      have hstep : ∀ (l : List Nat) (q : Prog), q.wf = true →
          q.ceilDividend k = some a → q.nodes[k]? = some d →
          (l.foldl step q).wf = true ∧ ∀ env, (l.foldl step q).holds env → q.holds env := by
        intro l; induction l with
        | nil => intro q hq _ _; exact ⟨hq, fun _ h => h⟩
        | cons j l ih =>
          intro q hq hcdq hdq; simp only [List.foldl_cons, step]
          cases hm : q.mulByFactor j d.w d.b with
          | none => exact ih q hq hcdq hdq
          | some tg =>
            obtain ⟨hw1, hh1⟩ := q.addCeilMulFact_sound k j tg a hq hcdq (fun env => by
              rw [hdq]; simp only [Option.elim_some]; exact q.mulByFactor_ok hq env hm)
            have hpres : ∀ i < q.nodes.size, (q.addCeilMulFact k j tg a).nodes[i]? = q.nodes[i]? := fun i hi => by
              unfold Prog.addCeilMulFact
              split
              · split
                · simp [Prog.ceilMulFactProg, Prog.guard3Prog, Array.getElem?_append_left hi]
                · rfl
              · rfl
            obtain ⟨hk, _⟩ := Array.getElem?_eq_some_iff.mp hdq
            obtain ⟨hw2, hh2⟩ := ih _ hw1 (Prog.ceilDividend_congr hq hpres hcdq) (by rw [hpres k hk, hdq])
            exact ⟨hw2, fun env h => hh1 env (hh2 env h)⟩
      exact hstep (List.range lim) p hwf hcd hd

theorem Prog.foldl_divFacts_sound (l : List Nat) (lim : Nat) (p : Prog) (hwf : p.wf = true) :
    (l.foldl (fun q k =>
      (((q.addDivFact k false).addDivFact k true).addCeilDivFact k false).addCeilDivFact k true
        |>.addCeilMulFactsFor k lim) p).wf = true ∧
      ∀ env, (l.foldl (fun q k =>
        (((q.addDivFact k false).addDivFact k true).addCeilDivFact k false).addCeilDivFact k true
          |>.addCeilMulFactsFor k lim) p).holds env → p.holds env := by
  induction l generalizing p with
  | nil => exact ⟨hwf, fun _ h => h⟩
  | cons k l ih =>
    obtain ⟨w1, h1⟩ := p.addDivFact_sound k false hwf
    obtain ⟨w2, h2⟩ := (p.addDivFact k false).addDivFact_sound k true w1
    obtain ⟨w3, h3⟩ := ((p.addDivFact k false).addDivFact k true).addCeilDivFact_sound k false w2
    obtain ⟨w4, h4⟩ := (((p.addDivFact k false).addDivFact k true).addCeilDivFact k false).addCeilDivFact_sound k true w3
    obtain ⟨w5, h5⟩ := ((((p.addDivFact k false).addDivFact k true).addCeilDivFact k false).addCeilDivFact k true).addCeilMulFactsFor_sound k lim w4
    obtain ⟨w6, h6⟩ := ih _ w5
    exact ⟨w6, fun env h => h1 env (h2 env (h3 env (h4 env (h5 env (h6 env h)))))⟩

theorem Prog.holds_of_withDivFacts (p : Prog) (hwf : p.wf = true) :
    p.withDivFacts.wf = true ∧ ∀ env, p.withDivFacts.holds env → p.holds env :=
  Prog.foldl_divFacts_sound _ p.nodes.size p hwf

theorem Prog.holds_of_check_divFacts (p : Prog) (hwf : p.wf = true)
    (proof : Array Std.Tactic.BVDecide.LRAT.IntAction)
    (h : Std.Tactic.BVDecide.LRAT.check proof p.withDivFacts.cnfS = true) : ∀ env, p.holds env :=
  let ⟨hw, hh⟩ := p.holds_of_withDivFacts hwf
  fun env => hh env (holds_of_check_simp _ hw proof h env)

end AIRLean.Symb
