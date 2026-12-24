import AIRLean.Prove.DagSem
import AIRLean.Sem.PackedFloat

/-!
# Finite-domain 4-bit / 8-bit packed decoder equivalence (`PackedDecode`)

Packed numeric / quantized kernels (FP4 E2M1, INT4, UINT4, FP8 E4M3, FP8 E5M2, UE8M0) often
implement the same 4-bit or 8-bit decode function with completely different bit-twiddling
expressions (e.g. shift-left + arithmetic-shift-right vs XOR + subtract for INT4 sign extension,
or branchless LUT vs shift/mask chains for FP4/FP8).

For any pure bit-vector sub-DAG with a single `.var` leaf `inp` of width `≤ inW` (`inW ≤ 8`),
exhaustive table evaluation over all `2 ^ inW` concrete inputs (at most 16 or 256 entries) is
total, fast, and **sound** (`evalTable_sound`, `tablesEq_sound`): if two pure single-variable
sub-DAGs agree on every entry of `evalTable`, then they produce bit-for-bit identical `BitVec outW`
values under *every* consistent valuation `V` of the DAG (`Dag.Cons`), without invoking SAT.
-/

namespace AIRLean.Prove.PackedDecode
open AIRLean.Symb AIRLean.Sem
open AIRLean.Sem.Group (Loc)

/-! ## Concrete single-variable evaluation -/

/-- Step function for concrete evaluation of `d` when `.var` node `inp` is assigned `v`
(and all other `.var` nodes are unused / 0). -/
def stepAt (d : Dag) (inp v : Nat) (get : Nat → PBV) (k : Nat) : PBV :=
  ⟨d.nodes[k]!.sem k (fun j => if j == inp then v else 0) get⟩

/-- Concrete node values of the first `min limit d.nodes.size` nodes of `d` when `.var` node
`inp` has value `v`. -/
def evalDagAt (d : Dag) (inp v : Nat) (limit : Nat := d.nodes.size) : Array PBV :=
  preVals (stepAt d inp v) (min limit d.nodes.size)

/-- Upper bound on the node indices needed to evaluate `out`. -/
def argLimit (d : Dag) : Arg → Nat
  | .imm _ => 0
  | .node i => min (i + 1) d.nodes.size

/-- Evaluate a pure-BV sub-DAG `out` at width `outW` on every concrete assignment
`0 .. 2 ^ inW - 1` for input `.var` node `inp` (total & fast for `inW ≤ 8`; returns `#[]`
when `inW > 8`). -/
def evalTable (d : Dag) (inp : Nat) (out : Arg) (inW outW : Nat) : Array Nat :=
  if inW ≤ 8 then
    let limit := argLimit d out
    (Array.range (2 ^ inW)).map fun v =>
      (out.val (getA (evalDagAt d inp v limit)) outW).toNat
  else #[]

/-! ## Linear-time pure single-variable structural check (`SingleVarOnly`) -/

/-- Step function for bottom-up linear-time check: node `k` is a pure BV sub-DAG whose only
`.var` leaf is `inp` (with width `≤ inW`), with all edges pointing strictly backwards. -/
def singleVarStep (d : Dag) (inp inW : Nat) (ok : Array Bool) (k : Nat) : Bool :=
  let n := d.nodes[k]!
  let argOK : Arg → Bool
    | .imm _ => true
    | .node i => i < k && ok.getD i false
  match n.op with
  | .var => k == inp && n.w ≤ inW
  | _ => argOK n.a && argOK n.b && argOK n.c

/-- Prefix array of `singleVarStep` results for `0 .. n - 1`. Runs in O(`n`) time regardless of
DAG sharing. -/
def singleVarPre (d : Dag) (inp inW : Nat) (n : Nat) : Array Bool :=
  (List.range n).foldl (fun ok k => ok.push (singleVarStep d inp inW ok k)) #[]

/-- Structural check: `out` is a pure bit-vector sub-DAG whose only `.var` leaf is node `inp`
(with width `≤ inW`) and whose internal edges all point strictly backwards. -/
def SingleVarOnly (d : Dag) (inp inW : Nat) (out : Arg) : Bool :=
  match out with
  | .imm _ => true
  | .node i =>
    if i < d.nodes.size then
      (singleVarPre d inp inW (i + 1)).getD i false
    else false

/-! ## Table equivalence & reference-table matching -/

/-- Exact bitwise table equality of two pure single-input BV sub-DAGs `a` and `b` at width
`outW` across all `2 ^ inW` concrete inputs (`inW ≤ 8`). Fails closed (`false`) if `inW > 8` or
if either sub-DAG fails `SingleVarOnly`. -/
def tablesEq (d : Dag) (inp : Nat) (a b : Arg) (inW outW : Nat) : Bool :=
  inW ≤ 8 &&
  SingleVarOnly d inp inW a &&
  SingleVarOnly d inp inW b &&
  evalTable d inp a inW outW == evalTable d inp b inW outW

/-- Exact 4-bit (16-entry) bitwise equivalence check (FP4 E2M1 / INT4 / UINT4 decoders). -/
def tablesEq4 (d : Dag) (inp : Nat) (a b : Arg) (outW : Nat) : Bool :=
  tablesEq d inp a b 4 outW

/-- Exact 8-bit (256-entry) bitwise equivalence check (FP8 E4M3 / E5M2 / UE8M0 / INT8 decoders). -/
def tablesEq8 (d : Dag) (inp : Nat) (a b : Arg) (outW : Nat) : Bool :=
  tablesEq d inp a b 8 outW

/-- Check that a pure single-input BV sub-DAG `out` matches a reference lookup table `ref`
bit-for-bit across all `2 ^ inW` inputs (`inW ≤ 8`). -/
def matchesTable (d : Dag) (inp : Nat) (out : Arg) (inW outW : Nat) (ref : Array Nat) : Bool :=
  inW ≤ 8 && SingleVarOnly d inp inW out && evalTable d inp out inW outW == ref

/-! ## Standard reference decoder tables (aligned with `Sem/PackedFloat.lean`) -/

/-- 16-entry OCP FP4 E2M1 → binary32 reference decode table (exact `UInt32` bit patterns as `Nat`). -/
def fp4E2M1F32Table : Array Nat :=
  (Array.range 16).map fun i => (PackedFloat.fp4E2M1ToF32 (UInt8.ofNat i)).toNat

/-- 16-entry signed INT4 → `outW`-bit two's-complement sign-extension reference table. -/
def int4SignedTable (outW : Nat := 32) : Array Nat :=
  (Array.range 16).map fun i => ((BitVec.ofNat 4 i).signExtend outW).toNat

/-- 256-entry OCP FP8 E4M3FN → binary32 reference decode table (exact `UInt32` bit patterns as `Nat`). -/
def fp8E4M3F32Table : Array Nat :=
  (Array.range 256).map fun i => (PackedFloat.fp8E4M3ToF32 (UInt8.ofNat i)).toNat

/-- 256-entry OCP FP8 E5M2 → binary32 reference decode table (exact `UInt32` bit patterns as `Nat`). -/
def fp8E5M2F32Table : Array Nat :=
  (Array.range 256).map fun i => (PackedFloat.fp8E5M2ToF32 (UInt8.ofNat i)).toNat

/-- 256-entry OCP FP8 UE8M0 → binary32 reference decode table (exact `UInt32` bit patterns as `Nat`). -/
def fp8UE8M0F32Table : Array Nat :=
  (Array.range 256).map fun i => (PackedFloat.fp8UE8M0ToF32 (UInt8.ofNat i)).toNat

theorem fp4E2M1F32Table_getElem {i : Nat} (hi : i < 16) :
    fp4E2M1F32Table[i]'(by simp [fp4E2M1F32Table, hi]) =
      (PackedFloat.fp4E2M1ToF32 (UInt8.ofNat i)).toNat := by
  simp [fp4E2M1F32Table]

theorem int4SignedTable_getElem (outW : Nat) {i : Nat} (hi : i < 16) :
    (int4SignedTable outW)[i]'(by simp [int4SignedTable, hi]) =
      ((BitVec.ofNat 4 i).signExtend outW).toNat := by
  simp [int4SignedTable]

theorem fp8E4M3F32Table_getElem {i : Nat} (hi : i < 256) :
    fp8E4M3F32Table[i]'(by simp [fp8E4M3F32Table, hi]) =
      (PackedFloat.fp8E4M3ToF32 (UInt8.ofNat i)).toNat := by
  simp [fp8E4M3F32Table]

theorem fp8E5M2F32Table_getElem {i : Nat} (hi : i < 256) :
    fp8E5M2F32Table[i]'(by simp [fp8E5M2F32Table, hi]) =
      (PackedFloat.fp8E5M2ToF32 (UInt8.ofNat i)).toNat := by
  simp [fp8E5M2F32Table]

theorem fp8UE8M0F32Table_getElem {i : Nat} (hi : i < 256) :
    fp8UE8M0F32Table[i]'(by simp [fp8UE8M0F32Table, hi]) =
      (PackedFloat.fp8UE8M0ToF32 (UInt8.ofNat i)).toNat := by
  simp [fp8UE8M0F32Table]

/-! ## Soundness proofs -/

private theorem singleVarPre_succ (d : Dag) (inp inW n : Nat) :
    singleVarPre d inp inW (n + 1) =
      (singleVarPre d inp inW n).push (singleVarStep d inp inW (singleVarPre d inp inW n) n) := by
  simp only [singleVarPre, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem singleVarPre_size (d : Dag) (inp inW n : Nat) :
    (singleVarPre d inp inW n).size = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [singleVarPre_succ, Array.size_push, ih]

private theorem singleVarPre_getD_le (d : Dag) (inp inW : Nat) {k n m : Nat}
    (hk : k < n) (hnm : n ≤ m) :
    (singleVarPre d inp inW m).getD k false = (singleVarPre d inp inW n).getD k false := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.lt_or_ge n (m + 1) with h | h
    · rw [singleVarPre_succ, getD_push_lt (by rw [singleVarPre_size]; omega)]
      exact ih (by omega)
    · rw [show n = m + 1 by omega]

private theorem singleVarPre_getD (d : Dag) (inp inW : Nat) {k n : Nat} (hk : k < n) :
    (singleVarPre d inp inW n).getD k false =
      singleVarStep d inp inW (singleVarPre d inp inW k) k := by
  rw [singleVarPre_getD_le d inp inW (Nat.lt_succ_self k) (by omega : k + 1 ≤ n),
    singleVarPre_succ, getD_push_eq (singleVarPre_size d inp inW k)]

private theorem node_sem_env_irrel (n : Node) (hne : n.op ≠ .var) (k : Nat)
    (env env' : Nat → Nat) (get : Nat → PBV) :
    n.sem k env get = n.sem k env' get := by
  obtain ⟨op, w, aw, a, b, c⟩ := n
  cases op <;> first | exact absurd rfl hne | rfl

/-- Any node `k < limit ≤ d.nodes.size` accepted by `singleVarPre d inp inW limit` evaluates
under `evalDagAt d inp ((V inp).bv.toNat % 2 ^ inW) limit` to the exact same `PBV` as under `V`. -/
private theorem evalDagAt_eq_of_singleVar {d : Dag} {inp inW limit : Nat} {V : Nat → PBV}
    {m0 mf : Loc → UInt8}
    (hlim : limit ≤ d.nodes.size)
    (hc : d.Cons V m0 mf) :
    ∀ k, k < limit →
      (singleVarPre d inp inW limit).getD k false = true →
      getA (evalDagAt d inp ((V inp).bv.toNat % 2 ^ inW) limit) k = V k := by
  let v := (V inp).bv.toNat % 2 ^ inW
  intro k
  refine Nat.strongRecOn (motive := fun k => k < limit →
      (singleVarPre d inp inW limit).getD k false = true →
      getA (evalDagAt d inp v limit) k = V k) k ?_
  intro k ih hk hok
  have hk_sz : k < d.nodes.size := Nat.lt_of_lt_of_le hk hlim
  have hmin : min limit d.nodes.size = limit := Nat.min_eq_left hlim
  rw [evalDagAt, hmin, preVals_getA _ hk]
  rw [singleVarPre_getD d inp inW hk] at hok
  unfold singleVarStep at hok
  dsimp only at hok
  change (⟨d.nodes[k]!.sem k (fun j => if j == inp then v else 0)
    (getA (preVals (stepAt d inp v) k))⟩ : PBV) = V k
  rw [getElem!_pos d.nodes k hk_sz] at hok ⊢
  obtain ⟨hw, hsem, -, -, -⟩ := hc k hk_sz
  by_cases hop : d.nodes[k].op = .var
  · rw [hop] at hok
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
    obtain ⟨rfl, hle⟩ := hok
    have hv_lt : (V k).bv.toNat < 2 ^ inW :=
      Nat.lt_of_lt_of_le (V k).bv.isLt (Nat.pow_le_pow_right (by omega) (by omega))
    have hv_eq : v = (V k).bv.toNat := Nat.mod_eq_of_lt hv_lt
    have hnv : d.nodes[k].sem k (fun j => if j == k then v else 0)
        (getA (preVals (stepAt d k v) k)) = BitVec.ofNat d.nodes[k].w (V k).bv.toNat := by
      cases hn : d.nodes[k] with
      | mk op w aw a b c =>
        simp only [hn] at hop
        subst hop
        simp only [Node.sem, beq_self_eq_true, ↓reduceIte, hv_eq]
    rw [hnv]
    cases hvk : V k with
    | mk bv =>
      rw [hvk] at hw
      dsimp only at hw ⊢
      subst hw
      simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · have hok' :
        (match d.nodes[k].a with
          | .imm _ => true | .node i => i < k && (singleVarPre d inp inW k).getD i false) = true ∧
        (match d.nodes[k].b with
          | .imm _ => true | .node i => i < k && (singleVarPre d inp inW k).getD i false) = true ∧
        (match d.nodes[k].c with
          | .imm _ => true | .node i => i < k && (singleVarPre d inp inW k).getD i false) = true := by
      cases h : d.nodes[k].op with
      | var => exact absurd h hop
      | _ =>
        rw [h] at hok
        simp only [Bool.and_eq_true] at hok
        exact ⟨hok.1.1, hok.1.2, hok.2⟩
    obtain ⟨ha_ok, hb_ok, hc_ok⟩ := hok'
    have harg : ∀ (x : Arg) (w : Nat),
        (match x with | .imm _ => true | .node i => i < k && (singleVarPre d inp inW k).getD i false) = true →
        x.val (getA (preVals (stepAt d inp v) k)) w = x.val V w := by
      intro x w hx
      cases x with
      | imm u => rfl
      | node i =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
        obtain ⟨hik, hiok⟩ := hx
        have hi_lim : i < limit := Nat.lt_trans hik hk
        have hi_ok_lim : (singleVarPre d inp inW limit).getD i false = true := by
          rw [singleVarPre_getD_le d inp inW hik (Nat.le_of_lt hk)]
          exact hiok
        have heq_i := ih i hik hi_lim hi_ok_lim
        rw [evalDagAt, hmin, preVals_getA_le _ hik (Nat.le_of_lt hk)] at heq_i
        simp only [Arg.val]
        rw [heq_i]
    have hnode_eq :
        d.nodes[k].sem k (fun j => if j == inp then v else 0)
            (getA (preVals (stepAt d inp v) k)) =
          d.nodes[k].sem k (fun _ => 0) V := by
      rw [node_sem_env_irrel _ hop k _ (fun _ => 0)]
      have ha' : ∀ w, d.nodes[k].a.val (getA (preVals (stepAt d inp v) k)) w = d.nodes[k].a.val V w :=
        fun w => harg d.nodes[k].a w ha_ok
      have hb' : ∀ w, d.nodes[k].b.val (getA (preVals (stepAt d inp v) k)) w = d.nodes[k].b.val V w :=
        fun w => harg d.nodes[k].b w hb_ok
      have hc' : ∀ w, d.nodes[k].c.val (getA (preVals (stepAt d inp v) k)) w = d.nodes[k].c.val V w :=
        fun w => harg d.nodes[k].c w hc_ok
      cases hn : d.nodes[k] with
      | mk op w aw a b c =>
        simp only [hn] at ha' hb' hc'
        simp only [Node.sem, ha', hb', hc']
    rw [hnode_eq, ← hsem hop]

/-- Soundness of `evalTable`: if `inW ≤ 8` and `out` passes `SingleVarOnly d inp inW`, then
under *every* consistent valuation `V` of `d`, the entry of `evalTable d inp out inW outW` at
`v := (V inp).bv.toNat % 2 ^ inW` equals `(out.val V outW).toNat`. -/
theorem evalTable_sound {d : Dag} {inp inW outW : Nat} {out : Arg} {V : Nat → PBV}
    {m0 mf : Loc → UInt8}
    (hw : inW ≤ 8)
    (hsv : SingleVarOnly d inp inW out = true)
    (hc : d.Cons V m0 mf) :
    (evalTable d inp out inW outW)[(V inp).bv.toNat % 2 ^ inW]? = some (out.val V outW).toNat := by
  let v := (V inp).bv.toNat % 2 ^ inW
  have hv_lt : v < 2 ^ inW := Nat.mod_lt _ (Nat.two_pow_pos inW)
  have htab : (evalTable d inp out inW outW)[v]? =
      some (out.val (getA (evalDagAt d inp v (argLimit d out))) outW).toNat := by
    simp only [evalTable, hw, ↓reduceIte, Array.getElem?_map, Array.getElem?_range, hv_lt,
      Option.map_some]
  rw [htab]
  congr 1
  cases out with
  | imm u => rfl
  | node i =>
    simp only [SingleVarOnly] at hsv
    split at hsv
    · rename_i hi
      have hlim : argLimit d (.node i) = i + 1 := Nat.min_eq_left hi
      rw [hlim]
      have heq : getA (evalDagAt d inp v (i + 1)) i = V i :=
        evalDagAt_eq_of_singleVar (d := d) (inp := inp) (inW := inW) (limit := i + 1)
          (V := V) (m0 := m0) (mf := mf) hi hc i (Nat.lt_succ_self i) hsv
      simp only [Arg.val]
      rw [heq]
    · simp at hsv

/-- Soundness of `tablesEq`: if two pure single-input BV sub-DAGs `a` and `b` pass `tablesEq`
across all `2 ^ inW` entries (`inW ≤ 8`), then `a.val V outW = b.val V outW` under *every*
consistent valuation `V` of `d`. -/
theorem tablesEq_sound {d : Dag} {inp inW outW : Nat} {a b : Arg} {V : Nat → PBV}
    {m0 mf : Loc → UInt8}
    (heq : tablesEq d inp a b inW outW = true)
    (hc : d.Cons V m0 mf) :
    a.val V outW = b.val V outW := by
  simp only [tablesEq, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at heq
  obtain ⟨⟨⟨hw, hsa⟩, hsb⟩, htab⟩ := heq
  have ha := evalTable_sound (outW := outW) hw hsa hc
  have hb := evalTable_sound (outW := outW) hw hsb hc
  rw [htab] at ha
  have hnat : (a.val V outW).toNat = (b.val V outW).toNat := Option.some.inj (ha.symm.trans hb)
  exact BitVec.eq_of_toNat_eq hnat

/-- Soundness of 4-bit (16-entry) packed decoder equivalence (`tablesEq4`). -/
theorem tablesEq4_sound {d : Dag} {inp outW : Nat} {a b : Arg} {V : Nat → PBV}
    {m0 mf : Loc → UInt8}
    (heq : tablesEq4 d inp a b outW = true)
    (hc : d.Cons V m0 mf) :
    a.val V outW = b.val V outW :=
  tablesEq_sound heq hc

/-- Soundness of 8-bit (256-entry) packed decoder equivalence (`tablesEq8`). -/
theorem tablesEq8_sound {d : Dag} {inp outW : Nat} {a b : Arg} {V : Nat → PBV}
    {m0 mf : Loc → UInt8}
    (heq : tablesEq8 d inp a b outW = true)
    (hc : d.Cons V m0 mf) :
    a.val V outW = b.val V outW :=
  tablesEq_sound heq hc

/-- Soundness of matching a pure single-input BV sub-DAG against a reference lookup table. -/
theorem matchesTable_sound {d : Dag} {inp inW outW : Nat} {out : Arg} {ref : Array Nat}
    {V : Nat → PBV} {m0 mf : Loc → UInt8}
    (hm : matchesTable d inp out inW outW ref = true)
    (hc : d.Cons V m0 mf) :
    ref[(V inp).bv.toNat % 2 ^ inW]? = some (out.val V outW).toNat := by
  simp only [matchesTable, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm
  obtain ⟨⟨hw, hsv⟩, htab⟩ := hm
  rw [← htab]
  exact evalTable_sound hw hsv hc

end AIRLean.Prove.PackedDecode
