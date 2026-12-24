import AIRLean.Symb.Formula
import AIRLean.Symb.Simp
import AIRLean.Overflow.KnownBits

/-!
# Known-bits analysis for `Symb.Prog` (`V44b`/`V45`)

Evaluates `AIRLean.KnownBits` forward across every node of a `Symb.Prog` bit-vector formula
(`Prog.knownBits`), proving:
* `Prog.knownBits_sound`: every node's inferred `KnownBits` mask is sound for every environment
  `env` on any well-formed program;
* `Prog.holds_of_knownBits`: when the goal bit's `KnownBits` forces bit 0 to `1`, the formula
  holds for every environment (pure-Lean proof without SAT).
-/

namespace AIRLean.Symb

open AIRLean.KnownBits

/-- Width-indexed packed `KnownBits` (paralleling `PBV`). -/
structure PKB where
  w : Nat
  kb : AIRLean.KnownBits w

def getKB (kbs : Array PKB) (i : Nat) : PKB := kbs.getD i ⟨0, KnownBits.top 0⟩

def PKB.Sound (p : PKB) (v : PBV) : Prop :=
  ∃ h : p.w = v.w, (h ▸ p.kb).Sound v.bv

def Arg.kb (get : Nat → PKB) (w : Nat) : Arg → AIRLean.KnownBits w
  | .node i =>
    let p := get i
    if p.w ≤ w then KnownBits.zext p.kb w else KnownBits.trunc p.kb w
  | .imm v => KnownBits.const (BitVec.ofNat w v)

theorem Arg.kb_sound (a : Arg) (w : Nat) {getKB : Nat → PKB} {getV : Nat → PBV}
    (h : ∀ i, a = .node i → (getKB i).Sound (getV i)) :
    (a.kb getKB w).Sound (a.val getV w) := by
  cases a with
  | imm v => exact KnownBits.sound_const (BitVec.ofNat w v)
  | node i =>
    have hi := h i rfl
    simp only [Arg.kb, Arg.val]
    generalize getKB i = p at hi ⊢
    generalize getV i = v at hi ⊢
    cases p with
    | mk pw pkb =>
      cases v with
      | mk vbv =>
        obtain ⟨hw, hs⟩ := hi
        dsimp only at hw hs ⊢
        subst hw
        split
        · next hle => exact KnownBits.sound_zext hle hs
        · next hgt => exact KnownBits.sound_trunc (by omega) hs

/-- Abstract transfer function of a `Symb.Node` in the `KnownBits` domain. -/
def Node.kb (n : Node) (get : Nat → PKB) : AIRLean.KnownBits n.w :=
  let x := n.a.kb get n.w
  let y := n.b.kb get n.w
  let xa := n.a.kb get n.aw
  match n.op with
  | .const v => KnownBits.const (BitVec.ofNat n.w v)
  | .add => KnownBits.add x y
  | .sub => KnownBits.sub x y
  | .mul =>
    if x.isConst && y.isConst then KnownBits.const (x.oneMask * y.oneMask)
    else if y.isConst then
      if y.oneMask == 0#n.w then KnownBits.const 0#n.w
      else match exactPow2? n.w y.oneMask.toNat with
        | some k => KnownBits.mulPow2 x k
        | none => KnownBits.top n.w
    else if x.isConst then
      if x.oneMask == 0#n.w then KnownBits.const 0#n.w
      else match exactPow2? n.w x.oneMask.toNat with
        | some k => KnownBits.mulPow2 y k
        | none => KnownBits.top n.w
    else KnownBits.top n.w
  | .neg => KnownBits.sub (KnownBits.const 0#n.w) x
  | .and => KnownBits.and x y
  | .or => KnownBits.or x y
  | .xor => KnownBits.xor x y
  | .not => KnownBits.not x
  | .shl => if y.isConst then KnownBits.shl x y.oneMask.toNat else KnownBits.top n.w
  | .lshr => if y.isConst then KnownBits.lshr x y.oneMask.toNat else KnownBits.top n.w
  | .zext => if n.aw ≤ n.w then KnownBits.zext xa n.w else KnownBits.trunc xa n.w
  | .sext => KnownBits.sext xa n.w
  | .extract lo => KnownBits.extract xa lo n.w
  | .concat => KnownBits.concatW n.aw n.w xa (n.b.kb get (n.w - n.aw))
  | .ite => KnownBits.join x y
  | _ => KnownBits.top n.w

theorem Node.kb_sound (n : Node) (k : Nat) (env : Nat → Nat)
    {getKB : Nat → PKB} {getV : Nat → PBV}
    (ha : ∀ i, n.a = .node i → (getKB i).Sound (getV i))
    (hb : ∀ i, n.b = .node i → (getKB i).Sound (getV i)) :
    (n.kb getKB).Sound (n.sem k env getV) := by
  have hx := n.a.kb_sound n.w ha
  have hy := n.b.kb_sound n.w hb
  have hxa := n.a.kb_sound n.aw ha
  cases hop : n.op <;> simp only [Node.kb, Node.sem, hop]
  · exact KnownBits.sound_top _
  · exact KnownBits.sound_const _
  · exact KnownBits.sound_add hx hy
  · exact KnownBits.sound_sub hx hy
  · split
    · next hxy =>
      simp only [Bool.and_eq_true] at hxy
      rw [KnownBits.sound_isConst hx hxy.1, KnownBits.sound_isConst hy hxy.2]
      exact KnownBits.sound_const _
    · split
      · next hyc =>
        have hyEq := KnownBits.sound_isConst hy hyc
        split
        · next hy0 =>
          simp only [beq_iff_eq] at hy0
          rw [hyEq, hy0, BitVec.mul_zero]
          exact KnownBits.sound_const _
        · split
          · next k2 hk2 =>
            obtain ⟨_, hpow⟩ := exactPow2?_ok hk2
            have hyPow : (n.b.kb getKB n.w).oneMask = BitVec.ofNat n.w (2 ^ k2) := by
              apply BitVec.eq_of_toNat_eq
              simp [← hpow, Nat.mod_eq_of_lt (n.b.kb getKB n.w).oneMask.isLt]
            rw [hyEq, hyPow]
            exact KnownBits.sound_mulPow2 k2 hx
          · exact KnownBits.sound_top _
      · split
        · next hxc =>
          have hxEq := KnownBits.sound_isConst hx hxc
          split
          · next hx0 =>
            simp only [beq_iff_eq] at hx0
            rw [hxEq, hx0, BitVec.zero_mul]
            exact KnownBits.sound_const _
          · split
            · next k2 hk2 =>
              obtain ⟨_, hpow⟩ := exactPow2?_ok hk2
              have hxPow : (n.a.kb getKB n.w).oneMask = BitVec.ofNat n.w (2 ^ k2) := by
                apply BitVec.eq_of_toNat_eq
                simp [← hpow, Nat.mod_eq_of_lt (n.a.kb getKB n.w).oneMask.isLt]
              rw [BitVec.mul_comm, hxEq, hxPow]
              exact KnownBits.sound_mulPow2 k2 hy
            · exact KnownBits.sound_top _
        · exact KnownBits.sound_top _
  · exact KnownBits.sound_top _
  · exact KnownBits.sound_top _
  · exact KnownBits.sound_top _
  · exact KnownBits.sound_top _
  · exact KnownBits.sound_top _
  · rw [← BitVec.zero_sub]
    exact KnownBits.sound_sub (KnownBits.sound_const 0#n.w) hx
  · exact KnownBits.sound_and hx hy
  · exact KnownBits.sound_or hx hy
  · exact KnownBits.sound_xor hx hy
  · exact KnownBits.sound_not hx
  · split
    · next hc =>
      have hyEq := KnownBits.sound_isConst hy hc
      rw [hyEq]
      exact KnownBits.sound_shl _ hx
    · exact KnownBits.sound_top _
  · split
    · next hc =>
      have hyEq := KnownBits.sound_isConst hy hc
      rw [hyEq]
      exact KnownBits.sound_lshr _ hx
    · exact KnownBits.sound_top _
  · exact KnownBits.sound_top _
  · split
    · next hle => exact KnownBits.sound_zext hle hxa
    · next hgt => exact KnownBits.sound_trunc (by omega) hxa
  · exact KnownBits.sound_sext hxa
  · exact KnownBits.sound_extract _ _ hxa
  · exact KnownBits.sound_concatW hxa (n.b.kb_sound (n.w - n.aw) hb)
  · cases ((n.c.val getV 1).getLsbD 0)
    · simpa using KnownBits.sound_join_right hy
    · simpa using KnownBits.sound_join_left hx
  · exact KnownBits.sound_top _
  · exact KnownBits.sound_top _
  · exact KnownBits.sound_top _
  · exact KnownBits.sound_top _
  · exact KnownBits.sound_top _

/-- Evaluate `KnownBits` forward over a list of nodes. -/
def runKB : List Node → Array PKB → Array PKB
  | [], acc => acc
  | n :: ns, acc => runKB ns (acc.push ⟨n.w, n.kb (getKB acc)⟩)

/-- Known-bits table for every node in `p`. -/
def Prog.knownBits (p : Prog) : Array PKB := runKB p.nodes.toList #[]

private theorem runKB_step (ns : List Node) (acc : Array PKB) :
    (runKB ns acc).size = acc.size + ns.length ∧
    ∀ j < acc.size, getKB (runKB ns acc) j = getKB acc j := by
  induction ns generalizing acc with
  | nil => exact ⟨by simp [runKB], fun _ _ => rfl⟩
  | cons n ns ih =>
    simp only [runKB, List.length_cons]
    obtain ⟨hsz, hag⟩ := ih (acc.push ⟨n.w, n.kb (getKB acc)⟩)
    refine ⟨by simp [hsz]; omega, fun j hj => ?_⟩
    rw [hag j (by simp; omega)]
    simp only [getKB, Array.getD, Array.size_push]
    have hj' : j < acc.size + 1 := by omega
    simp [hj, hj', Array.getElem_push_lt hj]

private theorem runKB_get (ns : List Node) (acc : Array PKB) (i : Nat) (hi : i < ns.length) :
    ∃ pre : Array PKB, pre.size = acc.size + i ∧
      (∀ j < pre.size, getKB (runKB ns acc) j = getKB pre j) ∧
      getKB (runKB ns acc) (acc.size + i) = ⟨ns[i].w, ns[i].kb (getKB pre)⟩ := by
  induction ns generalizing acc i with
  | nil => cases hi
  | cons n ns ih =>
    cases i with
    | zero =>
      refine ⟨acc, by simp, ?_, ?_⟩
      · intro j hj
        exact (runKB_step (n :: ns) acc).2 j hj
      · simp only [runKB, Nat.add_zero, List.getElem_cons_zero]
        have h1 := (runKB_step ns (acc.push ⟨n.w, n.kb (getKB acc)⟩)).2 acc.size (by simp)
        rw [h1]
        simp [getKB, Array.getD]
    | succ i' =>
      obtain ⟨pre, hsz, hag, hval⟩ := ih (acc.push ⟨n.w, n.kb (getKB acc)⟩) i' (by simpa using hi)
      refine ⟨pre, by simp at hsz; omega, hag, ?_⟩
      simpa [runKB, Array.size_push, Nat.add_assoc, Nat.add_comm 1 i'] using hval

theorem Prog.knownBits_size (p : Prog) : p.knownBits.size = p.nodes.size := by
  have := (runKB_step p.nodes.toList #[]).1
  simpa [Prog.knownBits] using this

theorem Prog.knownBits_sound (p : Prog) (hwf : p.wf = true) (env : Nat → Nat) :
    ∀ k < p.nodes.size, (getKB p.knownBits k).Sound (getA (p.vals env) k) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    obtain ⟨pre, hsz, hag, hval⟩ := runKB_get p.nodes.toList #[] k (by simpa using hk)
    simp only [Array.size_empty, Nat.zero_add] at hsz hval
    have hkb : getKB p.knownBits k = ⟨p.nodes[k].w, p.nodes[k].kb (getKB pre)⟩ := by
      simpa [Prog.knownBits] using hval
    have hveq := p.vals_eq hwf env k hk
    obtain ⟨ha_lt, hb_lt, _, _⟩ := p.wf_node hwf k hk
    rw [hkb, hveq]
    refine ⟨rfl, ?_⟩
    apply Node.kb_sound p.nodes[k] k env
    · intro i hai
      simp only [hai, Arg.before, decide_eq_true_eq] at ha_lt
      have heq := hag i (by omega)
      simp only [Prog.knownBits] at ih
      rw [← heq]
      exact ih i ha_lt (by omega)
    · intro i hbi
      simp only [hbi, Arg.before, decide_eq_true_eq] at hb_lt
      have heq := hag i (by omega)
      simp only [Prog.knownBits] at ih
      rw [← heq]
      exact ih i hb_lt (by omega)

/-- Pure-Lean tautology certificate via `KnownBits`: if bit 0 of the goal is known `1`,
the formula holds for every environment. -/
theorem Prog.holds_of_knownBits (p : Prog) (hwf : p.wf = true)
    (h1 : (p.goal.kb (getKB p.knownBits) 1).oneMask = 1#1) :
    ∀ env, p.holds env := by
  intro env
  have hg := p.wf_goal hwf
  have hsound : (p.goal.kb (getKB p.knownBits) 1).Sound (p.goal.val (getA (p.vals env)) 1) := by
    apply Arg.kb_sound
    intro i hi
    simp only [hi, Arg.before, decide_eq_true_eq] at hg
    exact p.knownBits_sound hwf env i hg
  have hbits := (KnownBits.sound_iff_bits _ _).mp hsound |>.2 0 (by omega)
  simp only [Prog.holds, Prog.goalBit]
  apply hbits
  rw [h1]
  rfl

end AIRLean.Symb
