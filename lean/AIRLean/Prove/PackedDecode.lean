import AIRLean.Prove.DagSem
import AIRLean.Sem.PackedFloat

/-! # Finite-domain 4-bit / 8-bit packed decoder equivalence (`PackedDecode`) -/

namespace AIRLean.Prove.PackedDecode
open AIRLean.Symb AIRLean.Sem
open AIRLean.Sem.Group (Loc)

def stepAt (d : Dag) (inp v : Nat) (get : Nat → PBV) (k : Nat) : PBV :=
  ⟨d.nodes[k]!.sem k (fun j => if j == inp then v else 0) get⟩

def evalDagAt (d : Dag) (inp v : Nat) (limit : Nat := d.nodes.size) : Array PBV :=
  preVals (stepAt d inp v) (min limit d.nodes.size)

def argLimit (d : Dag) : Arg → Nat
  | .imm _ => 0
  | .node i => min (i + 1) d.nodes.size

def evalTable (d : Dag) (inp : Nat) (out : Arg) (inW outW : Nat) : Array Nat :=
  if inW ≤ 8 then
    let limit := argLimit d out
    (Array.range (2 ^ inW)).map fun v => (out.val (getA (evalDagAt d inp v limit)) outW).toNat
  else #[]

private def singleVarArgOK (ok : Array Bool) (k : Nat) : Arg → Bool
  | .imm _ => true
  | .node i => i < k && ok.getD i false

def singleVarStep (d : Dag) (inp inW : Nat) (ok : Array Bool) (k : Nat) : Bool :=
  let n := d.nodes[k]!
  match n.op with
  | .var => k == inp && n.w ≤ inW
  | _ => singleVarArgOK ok k n.a && singleVarArgOK ok k n.b && singleVarArgOK ok k n.c

def singleVarPre (d : Dag) (inp inW : Nat) (n : Nat) : Array Bool :=
  (List.range n).foldl (fun ok k => ok.push (singleVarStep d inp inW ok k)) #[]

def SingleVarOnly (d : Dag) (inp inW : Nat) (out : Arg) : Bool :=
  match out with
  | .imm _ => true
  | .node i => if i < d.nodes.size then (singleVarPre d inp inW (i + 1)).getD i false else false

def tablesEq (d : Dag) (inp : Nat) (a b : Arg) (inW outW : Nat) : Bool :=
  inW ≤ 8 && SingleVarOnly d inp inW a && SingleVarOnly d inp inW b && evalTable d inp a inW outW == evalTable d inp b inW outW

def tablesEq4 (d : Dag) (inp : Nat) (a b : Arg) (outW : Nat) : Bool := tablesEq d inp a b 4 outW
def tablesEq8 (d : Dag) (inp : Nat) (a b : Arg) (outW : Nat) : Bool := tablesEq d inp a b 8 outW

def matchesTable (d : Dag) (inp : Nat) (out : Arg) (inW outW : Nat) (ref : Array Nat) : Bool :=
  inW ≤ 8 && SingleVarOnly d inp inW out && evalTable d inp out inW outW == ref

def fp4E2M1F32Table : Array Nat := (Array.range 16).map fun i => (PackedFloat.fp4E2M1ToF32 (UInt8.ofNat i)).toNat
def int4SignedTable (outW : Nat := 32) : Array Nat := (Array.range 16).map fun i => ((BitVec.ofNat 4 i).signExtend outW).toNat
def fp8E4M3F32Table : Array Nat := (Array.range 256).map fun i => (PackedFloat.fp8E4M3ToF32 (UInt8.ofNat i)).toNat
def fp8E5M2F32Table : Array Nat := (Array.range 256).map fun i => (PackedFloat.fp8E5M2ToF32 (UInt8.ofNat i)).toNat

private theorem singleVarPre_succ (d : Dag) (inp inW n : Nat) :
    singleVarPre d inp inW (n + 1) = (singleVarPre d inp inW n).push (singleVarStep d inp inW (singleVarPre d inp inW n) n) := by
  simp only [singleVarPre, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem singleVarPre_size (d : Dag) (inp inW n : Nat) : (singleVarPre d inp inW n).size = n := by
  induction n with | zero => rfl | succ n ih => rw [singleVarPre_succ, Array.size_push, ih]

private theorem singleVarPre_getD_le (d : Dag) (inp inW : Nat) {k n m : Nat} (hk : k < n) (hnm : n ≤ m) :
    (singleVarPre d inp inW m).getD k false = (singleVarPre d inp inW n).getD k false := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.lt_or_ge n (m + 1) with h | h
    · rw [singleVarPre_succ, getD_push_lt (by rw [singleVarPre_size]; omega)]; exact ih (by omega)
    · rw [show n = m + 1 by omega]

private theorem singleVarPre_getD (d : Dag) (inp inW : Nat) {k n : Nat} (hk : k < n) :
    (singleVarPre d inp inW n).getD k false = singleVarStep d inp inW (singleVarPre d inp inW k) k := by
  rw [singleVarPre_getD_le d inp inW (Nat.lt_succ_self k) (by omega : k + 1 ≤ n), singleVarPre_succ, getD_push_eq (singleVarPre_size d inp inW k)]

private theorem node_sem_env_irrel (n : Node) (hne : n.op ≠ .var) (k : Nat) (env env' : Nat → Nat) (get : Nat → PBV) :
    n.sem k env get = n.sem k env' get := by obtain ⟨op, _, _, _, _, _⟩ := n; cases op <;> first | exact absurd rfl hne | rfl

private theorem evalDagAt_eq_of_singleVar {d : Dag} {inp inW limit : Nat} {V : Nat → PBV} {m0 mf : Loc → UInt8}
    (hlim : limit ≤ d.nodes.size) (hc : d.Cons V m0 mf) :
    ∀ k, k < limit → (singleVarPre d inp inW limit).getD k false = true →
      getA (evalDagAt d inp ((V inp).bv.toNat % 2 ^ inW) limit) k = V k := by
  let v := (V inp).bv.toNat % 2 ^ inW
  intro k
  refine Nat.strongRecOn (motive := fun k => k < limit → (singleVarPre d inp inW limit).getD k false = true →
      getA (evalDagAt d inp v limit) k = V k) k fun k ih hk hok => ?_
  have hk_sz : k < d.nodes.size := Nat.lt_of_lt_of_le hk hlim
  have hmin : min limit d.nodes.size = limit := Nat.min_eq_left hlim
  rw [evalDagAt, hmin, preVals_getA _ hk]; rw [singleVarPre_getD d inp inW hk] at hok; unfold singleVarStep at hok; dsimp only at hok
  change (⟨d.nodes[k]!.sem k (fun j => if j == inp then v else 0) (getA (preVals (stepAt d inp v) k))⟩ : PBV) = V k
  rw [getElem!_pos d.nodes k hk_sz] at hok ⊢
  obtain ⟨hw, hsem, -, -, -⟩ := hc k hk_sz
  by_cases hop : d.nodes[k].op = .var
  · rw [hop] at hok; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok; obtain ⟨rfl, hle⟩ := hok
    have hv_eq : v = (V k).bv.toNat := Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (V k).bv.isLt (Nat.pow_le_pow_right (by omega) (by omega)))
    cases hn : d.nodes[k] with | mk op w aw a b c =>
      simp only [hn] at hop hw; subst hop; cases hvk : V k with | mk bv =>
        simp only [hvk] at hw; subst hw; simp only [Node.sem, beq_self_eq_true, ↓reduceIte, hv_eq]; rw [hvk]; simp [BitVec.ofNat_toNat]
  · have hok' : singleVarArgOK (singleVarPre d inp inW k) k d.nodes[k].a = true ∧
        singleVarArgOK (singleVarPre d inp inW k) k d.nodes[k].b = true ∧
        singleVarArgOK (singleVarPre d inp inW k) k d.nodes[k].c = true := by
      cases h : d.nodes[k].op with | var => exact absurd h hop | _ => rw [h] at hok; simp only [Bool.and_eq_true] at hok; exact ⟨hok.1.1, hok.1.2, hok.2⟩
    have harg : ∀ (x : Arg) (w : Nat), singleVarArgOK (singleVarPre d inp inW k) k x = true →
        x.val (getA (preVals (stepAt d inp v) k)) w = x.val V w := fun x w hx => by
      cases x with | imm _ => rfl | node i =>
        simp only [singleVarArgOK, Bool.and_eq_true, decide_eq_true_eq] at hx
        have heq_i := ih i hx.1 (Nat.lt_trans hx.1 hk) (by rw [singleVarPre_getD_le d inp inW hx.1 (Nat.le_of_lt hk)]; exact hx.2)
        rw [evalDagAt, hmin, preVals_getA_le _ hx.1 (Nat.le_of_lt hk)] at heq_i; simp only [Arg.val]; rw [heq_i]
    rw [node_sem_env_irrel _ hop k _ (fun _ => 0)]
    have hnode_eq : d.nodes[k].sem k (fun _ => 0) (getA (preVals (stepAt d inp v) k)) = d.nodes[k].sem k (fun _ => 0) V := by
      have ha' := fun w => harg _ w hok'.1; have hb' := fun w => harg _ w hok'.2.1; have hc' := fun w => harg _ w hok'.2.2
      cases hn : d.nodes[k] with | mk op w aw a b c => simp only [hn] at ha' hb' hc'; simp only [Node.sem, ha', hb', hc']
    rw [hnode_eq, ← hsem hop]

theorem evalTable_sound {d : Dag} {inp inW outW : Nat} {out : Arg} {V : Nat → PBV} {m0 mf : Loc → UInt8}
    (hw : inW ≤ 8) (hsv : SingleVarOnly d inp inW out = true) (hc : d.Cons V m0 mf) :
    (evalTable d inp out inW outW)[(V inp).bv.toNat % 2 ^ inW]? = some (out.val V outW).toNat := by
  let v := (V inp).bv.toNat % 2 ^ inW
  have hv_lt : v < 2 ^ inW := Nat.mod_lt _ (Nat.two_pow_pos inW)
  have htab : (evalTable d inp out inW outW)[v]? = some (out.val (getA (evalDagAt d inp v (argLimit d out))) outW).toNat := by
    simp only [evalTable, hw, ↓reduceIte, Array.getElem?_map, Array.getElem?_range, hv_lt, Option.map_some]
  rw [htab]; congr 1
  cases out with
  | imm _ => rfl
  | node i =>
    simp only [SingleVarOnly] at hsv; split at hsv
    · rename_i hi; rw [show argLimit d (.node i) = i + 1 from Nat.min_eq_left hi]
      simp only [Arg.val]; rw [evalDagAt_eq_of_singleVar hi hc i (Nat.lt_succ_self i) hsv]
    · simp at hsv

theorem tablesEq_sound {d : Dag} {inp inW outW : Nat} {a b : Arg} {V : Nat → PBV} {m0 mf : Loc → UInt8}
    (heq : tablesEq d inp a b inW outW = true) (hc : d.Cons V m0 mf) : a.val V outW = b.val V outW := by
  simp only [tablesEq, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at heq; obtain ⟨⟨⟨hw, hsa⟩, hsb⟩, htab⟩ := heq
  have ha := evalTable_sound (outW := outW) hw hsa hc; rw [htab] at ha
  exact BitVec.eq_of_toNat_eq (Option.some.inj (ha.symm.trans (evalTable_sound (outW := outW) hw hsb hc)))

theorem tablesEq4_sound {d : Dag} {inp outW : Nat} {a b : Arg} {V : Nat → PBV} {m0 mf : Loc → UInt8}
    (heq : tablesEq4 d inp a b outW = true) (hc : d.Cons V m0 mf) : a.val V outW = b.val V outW := tablesEq_sound heq hc

theorem tablesEq8_sound {d : Dag} {inp outW : Nat} {a b : Arg} {V : Nat → PBV} {m0 mf : Loc → UInt8}
    (heq : tablesEq8 d inp a b outW = true) (hc : d.Cons V m0 mf) : a.val V outW = b.val V outW := tablesEq_sound heq hc

theorem matchesTable_sound {d : Dag} {inp inW outW : Nat} {out : Arg} {ref : Array Nat} {V : Nat → PBV} {m0 mf : Loc → UInt8}
    (hm : matchesTable d inp out inW outW ref = true) (hc : d.Cons V m0 mf) :
    ref[(V inp).bv.toNat % 2 ^ inW]? = some (out.val V outW).toNat := by
  simp only [matchesTable, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm
  rw [← hm.2]; exact evalTable_sound hm.1.1 hm.1.2 hc

end AIRLean.Prove.PackedDecode
