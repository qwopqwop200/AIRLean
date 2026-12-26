import AIRLean.Prove.DagSem
import AIRLean.Prove.AtomicCell
import AIRLean.Prove.ProofUtil

/-!
# Indexed exact integer `Fold` reductions and `OutputFamily` tensor descriptors

Models exact `BitVec w` associative and commutative reductions (`IntRedOp`: `add`, `mul`, `and`,
`or`, `xor`, `umin`, `umax`, `smin`, `smax`) at arbitrary bit width `w : Nat` — covering exact
integer dot products such as `i8×i8→i32` / `s8×s8→i32` GEMM and integer reductions — together with
tiled splitting (`splitFold`, `concatFold`, `evalChunksFold`) and multi-dimensional strided affine
output tensor families (`OutputFamily`).

## Main results
* `IntRedOp.eval_comm`, `IntRedOp.eval_assoc` — all 9 integer reduction ops are commutative and
  associative at every bit width `w : Nat` (including `mul` and `w = 0`).
* `IntRedOp.eval_ident_left`, `IntRedOp.eval_ident_right` — `IntRedOp.ident w op` is a two-sided
  identity for `op.eval` at every bit width `w : Nat`.
* `foldBV_append` — `foldBV op init (xs ++ ys) = op.eval (foldBV op init xs) (foldBV op (op.ident w) ys)`.
* `foldBV_perm` — `List.Perm xs ys → foldBV op init xs = foldBV op init ys`.
* `evalIntFold_val` — `evalIntFold d f` preserves `Dag.Sub` and evaluates under any consistent `V`
  to `foldBV f.op initVal termVals`.
* `evalIntFold_split_eq` — splitting an `IntFold` into chunks `xs ++ ys` and reducing the chunks
  produces the bit-for-bit identical `BitVec w` result as naive unrolled reduction.
* `evalIntFold_chunks_eq` — multi-tile chunked reduction over any partition `chunks` with
  `chunks.flatten = f.terms` (e.g. `K = 16` split into `4 × 4` tiles) produces the bit-for-bit
  identical `BitVec w` result as naive unrolled reduction.
* `OutputFamily.disjoint_sound` — `OutputFamily.disjoint f1 f2 = true` guarantees non-overlapping
  byte intervals for all in-bounds coordinates of `f1` and `f2`.
-/

namespace AIRLean.Prove
open AIRLean.Symb
open AIRLean.Sem.Group (Loc)

/-- The 9 exact `BitVec w` associative and commutative integer reduction operations. -/
inductive IntRedOp where
  | add
  | mul
  | and
  | or
  | xor
  | umin
  | umax
  | smin
  | smax
  deriving BEq, Repr, Inhabited

/-- Exact `BitVec w` semantics of each `IntRedOp`. -/
def IntRedOp.eval {w : Nat} : IntRedOp → BitVec w → BitVec w → BitVec w
  | .add, x, y => x + y
  | .mul, x, y => x * y
  | .and, x, y => x &&& y
  | .or, x, y => x ||| y
  | .xor, x, y => x ^^^ y
  | .umin, x, y => if x.ult y then x else y
  | .umax, x, y => if x.ult y then y else x
  | .smin, x, y => if x.slt y then x else y
  | .smax, x, y => if x.slt y then y else x

/-- Two-sided identity element of each `IntRedOp` at width `w`:
* `0` for `add`, `or`, `xor`, `umax`;
* `1` for `mul`;
* `allOnes w` (`2^w - 1`) for `and`, `umin`;
* `2^(w - 1)` (`intMin w`) for `smax`;
* `2^(w - 1) - 1` (`intMax w`) for `smin`.
For `w = 0`, every branch produces `0#0`, the unique element of `BitVec 0`. -/
def IntRedOp.ident (w : Nat) : IntRedOp → BitVec w
  | .add | .or | .xor | .umax => BitVec.ofNat w 0
  | .mul => BitVec.ofNat w 1
  | .and | .umin => BitVec.allOnes w
  | .smax => BitVec.ofNat w (2 ^ (w - 1))
  | .smin => BitVec.ofNat w (2 ^ (w - 1) - 1)

/-- Immediate `Dag` operand encoding `IntRedOp.ident w op`. -/
def IntRedOp.identArg (w : Nat) (op : IntRedOp) : Arg :=
  .imm (op.ident w).toNat

/-- Lower `op` on two `w`-bit `Dag` operands into exact `Dag` nodes. -/
def IntRedOp.dagApply (d : Dag) (w : Nat) (op : IntRedOp) (a b : Arg) : Dag × Arg :=
  match op with
  | .add => d.bin .add w a b
  | .mul => d.bin .mul w a b
  | .and => d.bin .and w a b
  | .or => d.bin .or w a b
  | .xor => d.bin .xor w a b
  | .umin =>
    let (d, c) := d.cmp .ult w a b
    d.ite w c a b
  | .umax =>
    let (d, c) := d.cmp .ult w a b
    d.ite w c b a
  | .smin =>
    let (d, c) := d.cmp .slt w a b
    d.ite w c a b
  | .smax =>
    let (d, c) := d.cmp .slt w a b
    d.ite w c b a

/-- An indexed exact integer reduction over `terms` starting from `init` at bit width `width`. -/
structure IntFold where
  width : Nat
  op : IntRedOp
  init : Arg
  terms : List Arg
  deriving BEq, Repr, Inhabited

/-- Lower an `IntFold` into a `Dag` expression reducing `f.init` with every term in `f.terms`. -/
def evalIntFold (d : Dag) (f : IntFold) : Dag × Arg :=
  f.terms.foldl (fun (p : Dag × Arg) t => f.op.dagApply p.1 f.width p.2 t) (d, f.init)

/-- Split an `IntFold` at index `k`: the prefix keeps `f.init`, and the suffix starts from the
two-sided identity `f.op.identArg f.width`. -/
def splitFold (f : IntFold) (k : Nat) : IntFold × IntFold :=
  ({ f with terms := f.terms.take k },
   { f with init := f.op.identArg f.width, terms := f.terms.drop k })

/-- Evaluate a split `IntFold` by reducing both halves independently and combining with `f.op`. -/
def evalSplitFold (d : Dag) (f : IntFold) (k : Nat) : Dag × Arg :=
  let (f1, f2) := splitFold f k
  let (d, r1) := evalIntFold d f1
  let (d, r2) := evalIntFold d f2
  f.op.dagApply d f.width r1 r2

/-- Evaluate a multi-tile reduction over a list of term chunks: each chunk is reduced starting from
`op.identArg w`, and the chunk results are folded into `init` with `op`. -/
def evalChunksFold (d : Dag) (w : Nat) (op : IntRedOp) (init : Arg) (chunks : List (List Arg)) :
    Dag × Arg :=
  chunks.foldl (fun (p : Dag × Arg) ch =>
    let (d1, rCh) := evalIntFold p.1 { width := w, op, init := op.identArg w, terms := ch }
    op.dagApply d1 w p.2 rCh) (d, init)

/-- Partition a list into contiguous chunks of size `max 1 k`. Uses well-founded length decrease. -/
def chunkList {α : Type} (k : Nat) (xs : List α) : List (List α) :=
  match k with
  | 0 => if xs.isEmpty then [] else [xs]
  | s + 1 => go s xs
where
  go (s : Nat) : List α → List (List α)
    | [] => []
    | a :: as =>
      let chunk := (a :: as).take (s + 1)
      let rest := (a :: as).drop (s + 1)
      chunk :: go s rest
  termination_by l => l.length
  decreasing_by
    simp_wf
    omega

/-- Flattening `chunkList k xs` always recovers `xs`. -/
theorem chunkList_flatten {α : Type} (k : Nat) (xs : List α) :
    (chunkList k xs).flatten = xs := by
  unfold chunkList
  cases k with
  | zero =>
    cases xs with
    | nil => rfl
    | cons a as => simp
  | succ s =>
    exact go_flatten s xs
where
  go_flatten (s : Nat) : ∀ l : List α, (chunkList.go s l).flatten = l
    | [] => by rw [chunkList.go]; rfl
    | a :: as => by
      rw [chunkList.go, List.flatten_cons, go_flatten s ((a :: as).drop (s + 1)),
        List.take_append_drop]
  termination_by l => l.length
  decreasing_by
    simp_wf
    omega

/-- Pure semantic fold over `BitVec w`. -/
def foldBV {w : Nat} (op : IntRedOp) (init : BitVec w) (xs : List (BitVec w)) : BitVec w :=
  xs.foldl op.eval init

/-- Evaluate a list of symbolic `Dag` operands under valuation `V` at width `w`. -/
def evalFoldTerms (V : Nat → PBV) (w : Nat) (ts : List Arg) : List (BitVec w) :=
  ts.map fun t => t.val V w

/-! ## Algebraic properties of `IntRedOp.eval` at arbitrary width `w` -/

private def IntRedOp.toAtomic? : IntRedOp → Option AtomicRedOp
  | .add => some .add | .and => some .and | .or => some .or | .xor => some .xor
  | .umin => some .umin | .umax => some .umax | .smin => some .smin | .smax => some .smax
  | .mul => none

private theorem IntRedOp.eval_of_toAtomic? {op : IntRedOp} {a : AtomicRedOp}
    (h : op.toAtomic? = some a) {w : Nat} (x y : BitVec w) : op.eval x y = a.eval x y := by
  cases op <;> cases h <;> rfl

private theorem IntRedOp.ident_of_toAtomic? {op : IntRedOp} {a : AtomicRedOp}
    (h : op.toAtomic? = some a) (w : Nat) : op.ident w = a.ident w := by
  cases op <;> cases h <;> rfl

private theorem IntRedOp.dagApply_of_toAtomic? {op : IntRedOp} {a : AtomicRedOp}
    (h : op.toAtomic? = some a) (d : Dag) (w : Nat) (x y : Arg) :
    op.dagApply d w x y = a.dagApply d w x y := by
  cases op <;> cases h <;> rfl

private theorem IntRedOp.eq_mul_of_toAtomic?_none {op : IntRedOp} (h : op.toAtomic? = none) :
    op = .mul := by
  cases op <;> first | rfl | cases h

/-- All 9 `IntRedOp` operations are commutative at every bit width `w` (including `mul`). -/
theorem IntRedOp.eval_comm {w : Nat} (op : IntRedOp) (a b : BitVec w) :
    op.eval a b = op.eval b a := by
  cases h : op.toAtomic? with
  | some atOp => rw [eval_of_toAtomic? h, eval_of_toAtomic? h]; exact atOp.eval_comm a b
  | none => rw [eq_mul_of_toAtomic?_none h]; exact BitVec.mul_comm a b

/-- All 9 `IntRedOp` operations are associative at every bit width `w` (including `mul`). -/
theorem IntRedOp.eval_assoc {w : Nat} (op : IntRedOp) (a b c : BitVec w) :
    op.eval (op.eval a b) c = op.eval a (op.eval b c) := by
  cases h : op.toAtomic? with
  | some atOp => simp only [eval_of_toAtomic? h]; exact atOp.eval_assoc a b c
  | none => rw [eq_mul_of_toAtomic?_none h]; exact BitVec.mul_assoc a b c

/-- `IntRedOp.ident w op` is a left identity for `op.eval` at every bit width `w` (including `0`). -/
theorem IntRedOp.eval_ident_left {w : Nat} (op : IntRedOp) (a : BitVec w) :
    op.eval (IntRedOp.ident w op) a = a := by
  cases h : op.toAtomic? with
  | some atOp => rw [ident_of_toAtomic? h, eval_of_toAtomic? h]; exact atOp.eval_ident_left a
  | none =>
    rw [eq_mul_of_toAtomic?_none h]
    cases w with
    | zero => exact ProofUtil.bitvec0_eq _ _
    | succ _ => exact BitVec.one_mul a

/-- `IntRedOp.ident w op` is a right identity for `op.eval` at every bit width `w` (including `0`). -/
theorem IntRedOp.eval_ident_right {w : Nat} (op : IntRedOp) (a : BitVec w) :
    op.eval a (IntRedOp.ident w op) = a := by
  rw [op.eval_comm, op.eval_ident_left]

/-- Evaluating `op.identArg w` at width `w` under any valuation `V` gives `op.ident w`. -/
theorem IntRedOp.val_identArg (w : Nat) (op : IntRedOp) (V : Nat → PBV) :
    (op.identArg w).val V w = op.ident w := by
  simp only [IntRedOp.identArg, Arg.val, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-! ## Algebraic properties of `foldBV` -/

private theorem foldBV_shift {w : Nat} (op : IntRedOp) :
    ∀ (xs : List (BitVec w)) (a b : BitVec w),
      foldBV op (op.eval a b) xs = op.eval a (foldBV op b xs)
  | [], _, _ => rfl
  | x :: xs, a, b => by
    simp only [foldBV, List.foldl_cons, op.eval_assoc]
    exact foldBV_shift op xs a (op.eval b x)

/-- Splitting a list `xs ++ ys` splits `foldBV` into independent prefix and suffix reductions
combined by `op.eval`. -/
theorem foldBV_append {w : Nat} (op : IntRedOp) (init : BitVec w) (xs ys : List (BitVec w)) :
    foldBV op init (xs ++ ys) = op.eval (foldBV op init xs) (foldBV op (op.ident w) ys) := by
  rw [← foldBV_shift op ys (foldBV op init xs) (op.ident w), op.eval_ident_right]
  simp only [foldBV, List.foldl_append]

/-- Folding over any permutation of terms produces the bit-for-bit identical `BitVec w`. -/
theorem foldBV_perm {w : Nat} (op : IntRedOp) {xs ys : List (BitVec w)}
    (hperm : List.Perm xs ys) :
    ∀ init : BitVec w, foldBV op init xs = foldBV op init ys := by
  induction hperm with
  | nil => intro _; rfl
  | cons x _ ih => intro init; exact ih (op.eval init x)
  | swap x y l => intro init; simp only [foldBV, List.foldl_cons, op.eval_assoc, op.eval_comm y x]
  | trans _ _ ih1 ih2 => intro init; exact (ih1 init).trans (ih2 init)

/-- Multi-tile reduction over `chunks` equals flat `foldBV` over `chunks.flatten`. -/
theorem foldBV_chunks {w : Nat} (op : IntRedOp) (chunks : List (List (BitVec w))) :
    ∀ init : BitVec w,
      chunks.foldl (fun acc ch => op.eval acc (foldBV op (op.ident w) ch)) init =
        foldBV op init chunks.flatten := by
  induction chunks with
  | nil => intro _; rfl
  | cons ch rest ih =>
    intro init
    simp only [List.foldl_cons, List.flatten_cons, ih]
    rw [← foldBV_shift op ch init (op.ident w), op.eval_ident_right]
    simp only [foldBV, List.foldl_append]

/-! ## Soundness of `Dag` lowering for `IntRedOp` and `IntFold` -/

/-- `IntRedOp.dagApply` extends the DAG (`Dag.Sub`) and computes `op.eval` under every
consistent valuation `V`. -/
theorem IntRedOp.dagApply_val {d d' : Dag} {w : Nat} {op : IntRedOp} {a b r : Arg}
    (h : op.dagApply d w a b = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf → r.val V w = op.eval (a.val V w) (b.val V w) := by
  cases hto : op.toAtomic? with
  | some atOp =>
    rw [dagApply_of_toAtomic? hto] at h
    obtain ⟨hs, hv⟩ := atOp.dagApply_val h
    exact ⟨hs, fun V m0 mf hc => by rw [hv V m0 mf hc, eval_of_toAtomic? hto]⟩
  | none =>
    have hmul := eq_mul_of_toAtomic?_none hto; subst hmul
    obtain ⟨hs, hv⟩ := bin_val (by simp) h
    exact ⟨hs, fun V m0 mf hc => by simpa [Node.sem, IntRedOp.eval] using hv V m0 mf hc⟩

private theorem foldl_dag_val {α : Type} {w : Nat} (step : Dag → Arg → α → Dag × Arg)
    (sem : (Nat → PBV) → BitVec w → α → BitVec w)
    (hstep : ∀ d d' acc x r, step d acc x = (d', r) →
      d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf → r.val V w = sem V (acc.val V w) x) :
    ∀ (xs : List α) (d d' : Dag) (acc r : Arg),
      xs.foldl (fun p x => step p.1 p.2 x) (d, acc) = (d', r) →
      d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf → r.val V w = xs.foldl (sem V) (acc.val V w)
  | [], d, d', acc, r, h => by
    simp only [List.foldl_nil, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨Dag.Sub.refl _, fun _ _ _ _ => rfl⟩
  | x :: xs, d, d', acc, r, h => by
    simp only [List.foldl_cons] at h
    rcases h1 : step d acc x with ⟨d1, acc1⟩
    rw [h1] at h
    obtain ⟨hs1, hv1⟩ := hstep d d1 acc x acc1 h1
    obtain ⟨hs2, hv2⟩ := foldl_dag_val step sem hstep xs d1 d' acc1 r h
    exact ⟨hs1.trans hs2, fun V m0 mf hc => by rw [hv2 V m0 mf hc, hv1 V m0 mf (hc.mono hs2)]; rfl⟩

/-- **Exact evaluation of `evalIntFold`**: `evalIntFold d f` preserves `Dag.Sub` and evaluates
under any consistent `V` to `foldBV f.op (f.init.val V f.width) (evalFoldTerms V f.width f.terms)`. -/
theorem evalIntFold_val {d d' : Dag} {f : IntFold} {r : Arg}
    (h : evalIntFold d f = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf →
      r.val V f.width =
        foldBV f.op (f.init.val V f.width) (evalFoldTerms V f.width f.terms) := by
  obtain ⟨hs, hv⟩ := foldl_dag_val (fun d acc t => f.op.dagApply d f.width acc t)
    (fun V acc t => f.op.eval acc (t.val V f.width)) (fun _ _ _ _ _ => IntRedOp.dagApply_val)
    f.terms d d' f.init r h
  exact ⟨hs, fun V m0 mf hc => by simpa [foldBV, evalFoldTerms, List.foldl_map] using hv V m0 mf hc⟩

/-- **Exact split-fold equivalence**: splitting an `IntFold` at any index `k` into `xs ++ ys`
(where `xs = f.terms.take k`, `ys = f.terms.drop k`) and reducing both chunks produces the
bit-for-bit identical `BitVec w` result as naive unrolled reduction `evalIntFold`. -/
theorem evalIntFold_split_eq {d1 d1' d2 d2' : Dag} {f : IntFold} {k : Nat} {rSplit rNaive : Arg}
    (hSplit : evalSplitFold d1 f k = (d1', rSplit))
    (hNaive : evalIntFold d2 f = (d2', rNaive))
    {V : Nat → PBV} {m0 mf : Loc → UInt8}
    (hcSplit : d1'.Cons V m0 mf) (hcNaive : d2'.Cons V m0 mf) :
    rSplit.val V f.width = rNaive.val V f.width := by
  unfold evalSplitFold at hSplit
  dsimp only [splitFold] at hSplit
  rcases hA : evalIntFold d1 { f with terms := f.terms.take k } with ⟨dA, rA⟩
  rcases hB : evalIntFold dA { f with init := f.op.identArg f.width, terms := f.terms.drop k } with ⟨dB, rB⟩
  rw [hA, hB] at hSplit
  dsimp only at hSplit
  obtain ⟨hsA, hvA⟩ := evalIntFold_val hA
  obtain ⟨hsB, hvB⟩ := evalIntFold_val hB
  obtain ⟨hsC, hvC⟩ := IntRedOp.dagApply_val hSplit
  obtain ⟨-, hvN⟩ := evalIntFold_val hNaive
  rw [hvC V m0 mf hcSplit, hvA V m0 mf ((hcSplit.mono hsC).mono hsB),
    hvB V m0 mf (hcSplit.mono hsC), hvN V m0 mf hcNaive]
  simp only [IntRedOp.val_identArg]
  rw [← foldBV_append]
  simp only [evalFoldTerms, ← List.map_append, List.take_append_drop]

/-- **Permutation equivalence for `evalIntFold`**: any two `IntFold`s with the same `width`, `op`,
`init` and permuted term lists evaluate to the bit-for-bit identical `BitVec`. -/
theorem evalIntFold_perm_eq {d1 d1' d2 d2' : Dag} {f1 f2 : IntFold} {r1 r2 : Arg}
    (hw : f1.width = f2.width) (hop : f1.op = f2.op) (hinit : f1.init = f2.init)
    (hperm : List.Perm f1.terms f2.terms)
    (h1 : evalIntFold d1 f1 = (d1', r1))
    (h2 : evalIntFold d2 f2 = (d2', r2))
    {V : Nat → PBV} {m0 mf : Loc → UInt8}
    (hc1 : d1'.Cons V m0 mf) (hc2 : d2'.Cons V m0 mf) :
    r1.val V f1.width = r2.val V f1.width := by
  obtain ⟨-, hv1⟩ := evalIntFold_val h1
  obtain ⟨-, hv2⟩ := evalIntFold_val h2
  rw [hv1 V m0 mf hc1, hw, hv2 V m0 mf hc2, hop, hinit]
  exact foldBV_perm f2.op (List.Perm.map _ hperm) (f2.init.val V f2.width)

private theorem evalChunksFold_val_aux {w : Nat} {op : IntRedOp}
    (chunks : List (List Arg)) (d d' : Dag) (acc r : Arg)
    (h : evalChunksFold d w op acc chunks = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf →
      r.val V w = foldBV op (acc.val V w) (evalFoldTerms V w chunks.flatten) := by
  obtain ⟨hs, hv⟩ := foldl_dag_val
    (fun d acc ch =>
      let (d1, rCh) := evalIntFold d { width := w, op, init := op.identArg w, terms := ch }
      op.dagApply d1 w acc rCh)
    (fun V acc ch => op.eval acc (foldBV op (op.ident w) (evalFoldTerms V w ch)))
    (fun d d' acc ch r hstep => by
      dsimp only at hstep
      rcases hCh : evalIntFold d { width := w, op, init := op.identArg w, terms := ch } with ⟨d1, rCh⟩
      rw [hCh] at hstep
      obtain ⟨hsCh, hvCh⟩ := evalIntFold_val hCh
      obtain ⟨hsComb, hvComb⟩ := IntRedOp.dagApply_val hstep
      exact ⟨hsCh.trans hsComb, fun V m0 mf hc => by
        rw [hvComb V m0 mf hc, hvCh V m0 mf (hc.mono hsComb), IntRedOp.val_identArg]⟩)
    chunks d d' acc r h
  refine ⟨hs, fun V m0 mf hc => ?_⟩
  rw [hv V m0 mf hc]
  have hch := foldBV_chunks op (chunks.map (evalFoldTerms V w)) (acc.val V w)
  simp only [List.foldl_map] at hch
  rw [hch]; simp only [evalFoldTerms, List.map_flatten]; rfl

/-- **Multi-tile chunked reduction equivalence**: splitting `f.terms` into any partition `chunks`
with `chunks.flatten = f.terms` (e.g., `K = 16` split into `4 × 4` tiles for `i8×i8→i32` GEMM) and
reducing each chunk independently before combining produces the **bit-for-bit identical `BitVec w`**
result as naive unrolled `evalIntFold`. -/
theorem evalIntFold_chunks_eq {d1 d1' d2 d2' : Dag} {f : IntFold} {chunks : List (List Arg)}
    {rTiled rNaive : Arg}
    (hflat : chunks.flatten = f.terms)
    (hTiled : evalChunksFold d1 f.width f.op f.init chunks = (d1', rTiled))
    (hNaive : evalIntFold d2 f = (d2', rNaive))
    {V : Nat → PBV} {m0 mf : Loc → UInt8}
    (hcTiled : d1'.Cons V m0 mf) (hcNaive : d2'.Cons V m0 mf) :
    rTiled.val V f.width = rNaive.val V f.width := by
  obtain ⟨-, hvT⟩ := evalChunksFold_val_aux chunks d1 d1' f.init rTiled hTiled
  obtain ⟨-, hvN⟩ := evalIntFold_val hNaive
  rw [hvT V m0 mf hcTiled, hvN V m0 mf hcNaive, hflat]

/-! ## Multi-dimensional strided affine `OutputFamily` -/

/-- A multi-dimensional strided affine output tensor family in a flat byte buffer starting at
`base`, with `rank` axes, per-axis `extents`, per-axis element `strides`, and element width
`elemBytes`. -/
structure OutputFamily where
  rank : Nat
  extents : List Nat
  strides : List Nat
  base : Nat
  elemBytes : Nat
  deriving BEq, Repr, Inhabited

/-- Linear element offset of coordinate tuple `coords` under `strides`. -/
def dotNat : List Nat → List Nat → Nat
  | [], _ => 0
  | _, [] => 0
  | c :: cs, s :: ss => c * s + dotNat cs ss

/-- Maximum linear element offset across all in-bounds coordinates (when extents are positive). -/
def maxDotNat : List Nat → List Nat → Nat
  | [], _ => 0
  | _, [] => 0
  | e :: es, s :: ss => (e - 1) * s + maxDotNat es ss

/-- Linear element offset of `coords` in `fam`. -/
def OutputFamily.elemOffset (fam : OutputFamily) (coords : List Nat) : Nat :=
  dotNat coords fam.strides

/-- Byte offset of `coords` in `fam`. -/
def OutputFamily.byteOffset (fam : OutputFamily) (coords : List Nat) : Nat :=
  fam.base + fam.elemOffset coords * fam.elemBytes

/-- Check whether `coords` is a valid in-bounds coordinate tuple of `fam`. -/
def OutputFamily.inBounds (fam : OutputFamily) (coords : List Nat) : Bool :=
  coords.length == fam.rank && fam.extents.length == fam.rank &&
    (List.zipWith (fun c e => decide (c < e)) coords fam.extents).all id

/-- Check whether `fam` represents an empty (or malformed) output region. -/
def OutputFamily.isEmpty (fam : OutputFamily) : Bool :=
  fam.extents.length != fam.rank || fam.strides.length != fam.rank ||
    fam.elemBytes == 0 || fam.extents.any (· == 0)

/-- Exclusive upper byte bound of all elements in `fam`. -/
def OutputFamily.endByte (fam : OutputFamily) : Nat :=
  if fam.isEmpty then fam.base
  else fam.base + (maxDotNat fam.extents fam.strides + 1) * fam.elemBytes

/-- Decidable check that two `OutputFamily` regions are byte-disjoint. -/
def OutputFamily.disjoint (f1 f2 : OutputFamily) : Bool :=
  f1.isEmpty || f2.isEmpty || decide (f1.endByte ≤ f2.base) || decide (f2.endByte ≤ f1.base)

/-- Decidable check that two coordinates in the same `OutputFamily` target disjoint byte ranges. -/
def OutputFamily.elemDisjoint (fam : OutputFamily) (c1 c2 : List Nat) : Bool :=
  let o1 := fam.byteOffset c1
  let o2 := fam.byteOffset c2
  decide (o1 + fam.elemBytes ≤ o2) || decide (o2 + fam.elemBytes ≤ o1)

private theorem dotNat_le_maxDotNat :
    ∀ (cs es ss : List Nat),
      cs.length = es.length →
      (List.zipWith (fun c e => decide (c < e)) cs es).all id = true →
      dotNat cs ss ≤ maxDotNat es ss
  | [], [], _, _, _ | _ :: _, _ :: _, [], _, _ => by simp [dotNat, maxDotNat]
  | _ :: _, [], _, hlen, _ | [], _ :: _, _, hlen, _ => by simp at hlen
  | c :: cs, e :: es, s :: ss, hlen, hall => by
    simp only [List.zipWith_cons_cons, List.all_cons, id_eq, Bool.and_eq_true, decide_eq_true_eq] at hall
    have := dotNat_le_maxDotNat cs es ss (by simpa using hlen) hall.2
    have := Nat.mul_le_mul_right s (show c ≤ e - 1 by omega)
    simp only [dotNat, maxDotNat]; omega

private theorem extents_no_zero_of_inBounds (cs es : List Nat) (hlen : cs.length = es.length)
    (hall : (List.zipWith (fun c e => decide (c < e)) cs es).all id = true) :
    es.any (· == 0) = false := by
  rw [List.any_eq_false]
  intro e he
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
  have hlt := (List.all_eq_true.mp hall) (decide (cs[i]'(by omega) < es[i]))
    (List.mem_iff_getElem.mpr ⟨i, by simp [hlen, hi], by simp⟩)
  simp only [id_eq, decide_eq_true_eq] at hlt
  simp only [beq_iff_eq]; omega

private theorem isEmpty_false_of_inBounds {fam : OutputFamily} {coords : List Nat}
    (hb : fam.inBounds coords = true) (hstrides : fam.strides.length = fam.rank)
    (helem : 0 < fam.elemBytes) : fam.isEmpty = false := by
  simp only [OutputFamily.inBounds, Bool.and_eq_true, beq_iff_eq] at hb
  simp [OutputFamily.isEmpty, hb.1.2, hstrides, beq_eq_false_iff_ne.mpr (Nat.ne_of_gt helem),
    extents_no_zero_of_inBounds coords fam.extents (by omega) hb.2]

/-- Every in-bounds coordinate of a non-empty `OutputFamily` lies within `[fam.base, fam.endByte)`. -/
theorem OutputFamily.byteOffset_in_span {fam : OutputFamily} {coords : List Nat}
    (hb : fam.inBounds coords = true)
    (hstrides : fam.strides.length = fam.rank)
    (helem : 0 < fam.elemBytes) :
    fam.base ≤ fam.byteOffset coords ∧ fam.byteOffset coords + fam.elemBytes ≤ fam.endByte := by
  have hne := isEmpty_false_of_inBounds hb hstrides helem
  simp only [OutputFamily.inBounds, Bool.and_eq_true, beq_iff_eq] at hb
  have hdot := dotNat_le_maxDotNat coords fam.extents fam.strides (by omega) hb.2
  have hle := Nat.mul_le_mul_right fam.elemBytes (Nat.add_le_add_right hdot 1)
  simp only [OutputFamily.endByte, hne, Bool.false_eq_true, ↓reduceIte,
    OutputFamily.byteOffset, OutputFamily.elemOffset, Nat.add_mul, Nat.one_mul] at hle ⊢
  omega

/-- **Soundness of `OutputFamily.disjoint`**: if `f1.disjoint f2 = true`, then every in-bounds
element of `f1` and every in-bounds element of `f2` occupy strictly disjoint byte ranges. -/
theorem OutputFamily.disjoint_sound {f1 f2 : OutputFamily} {c1 c2 : List Nat}
    (hdisj : f1.disjoint f2 = true)
    (hb1 : f1.inBounds c1 = true) (hb2 : f2.inBounds c2 = true)
    (hs1 : f1.strides.length = f1.rank) (hs2 : f2.strides.length = f2.rank)
    (he1 : 0 < f1.elemBytes) (he2 : 0 < f2.elemBytes) :
    f1.byteOffset c1 + f1.elemBytes ≤ f2.byteOffset c2 ∨
      f2.byteOffset c2 + f2.elemBytes ≤ f1.byteOffset c1 := by
  have ⟨hlo1, hhi1⟩ := OutputFamily.byteOffset_in_span hb1 hs1 he1
  have ⟨hlo2, hhi2⟩ := OutputFamily.byteOffset_in_span hb2 hs2 he2
  simp only [OutputFamily.disjoint, isEmpty_false_of_inBounds hb1 hs1 he1,
    isEmpty_false_of_inBounds hb2 hs2 he2, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq] at hdisj
  rcases hdisj with h12 | h21
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

end AIRLean.Prove
