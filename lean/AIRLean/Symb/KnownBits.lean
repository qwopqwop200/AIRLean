import AIRLean.Symb.Formula
import AIRLean.Symb.Simp
import AIRLean.Overflow.KnownBits
import AIRLean.Symb.ProofUtil

/-!
# Known-bits analysis for `Symb.Prog` (`Prog.knownBits_sound`, `Prog.holds_of_knownBits`)
-/

namespace AIRLean.Symb
open AIRLean.KnownBits

structure PKB where
  w : Nat
  kb : AIRLean.KnownBits w

def getKB (kbs : Array PKB) (i : Nat) : PKB := kbs.getD i ⟨0, KnownBits.top 0⟩
def PKB.Sound (p : PKB) (v : PBV) : Prop := ∃ h : p.w = v.w, (h ▸ p.kb).Sound v.bv

def Arg.kb (get : Nat → PKB) (w : Nat) : Arg → AIRLean.KnownBits w
  | .node i => let p := get i; if p.w ≤ w then KnownBits.zext p.kb w else KnownBits.trunc p.kb w
  | .imm v => KnownBits.const (BitVec.ofNat w v)

theorem Arg.kb_sound (a : Arg) (w : Nat) {getKB : Nat → PKB} {getV : Nat → PBV}
    (h : ∀ i, a = .node i → (getKB i).Sound (getV i)) : (a.kb getKB w).Sound (a.val getV w) := by
  cases a with
  | imm v => exact KnownBits.sound_const (BitVec.ofNat w v)
  | node i =>
    have hi := h i rfl; simp only [Arg.kb, Arg.val]
    generalize getKB i = p at hi ⊢; generalize getV i = v at hi ⊢
    cases p; cases v; obtain ⟨hw, hs⟩ := hi; dsimp only at hw hs ⊢; subst hw
    split
    · exact KnownBits.sound_zext ‹_› hs
    · exact KnownBits.sound_trunc (by omega) hs

def Node.kb (n : Node) (get : Nat → PKB) : AIRLean.KnownBits n.w :=
  let (x, y, xa) := (n.a.kb get n.w, n.b.kb get n.w, n.a.kb get n.aw)
  match n.op with
  | .const v => KnownBits.const (BitVec.ofNat n.w v)
  | .add => KnownBits.add x y | .sub => KnownBits.sub x y
  | .mul =>
    if x.isConst && y.isConst then KnownBits.const (x.oneMask * y.oneMask)
    else if y.isConst then kbMulConst x y (KnownBits.top n.w)
    else if x.isConst then kbMulConst y x (KnownBits.top n.w)
    else KnownBits.top n.w
  | .neg => KnownBits.sub (KnownBits.const 0#n.w) x
  | .and => KnownBits.and x y | .or => KnownBits.or x y | .xor => KnownBits.xor x y | .not => KnownBits.not x
  | .shl => if y.isConst then KnownBits.shl x y.oneMask.toNat else KnownBits.top n.w
  | .lshr => if y.isConst then KnownBits.lshr x y.oneMask.toNat else KnownBits.top n.w
  | .zext => if n.aw ≤ n.w then KnownBits.zext xa n.w else KnownBits.trunc xa n.w
  | .sext => KnownBits.sext xa n.w | .extract lo => KnownBits.extract xa lo n.w
  | .concat => KnownBits.concatW n.aw n.w xa (n.b.kb get (n.w - n.aw))
  | .ite => KnownBits.join x y | _ => KnownBits.top n.w

theorem Node.kb_sound (n : Node) (k : Nat) (env : Nat → Nat) {getKB : Nat → PKB} {getV : Nat → PBV}
    (ha : ∀ i, n.a = .node i → (getKB i).Sound (getV i))
    (hb : ∀ i, n.b = .node i → (getKB i).Sound (getV i)) : (n.kb getKB).Sound (n.sem k env getV) := by
  have hx := n.a.kb_sound n.w ha; have hy := n.b.kb_sound n.w hb; have hxa := n.a.kb_sound n.aw ha
  cases hop : n.op <;> simp only [Node.kb, Node.sem, hop]
  case const => exact KnownBits.sound_const _
  case add => exact KnownBits.sound_add hx hy
  case sub => exact KnownBits.sound_sub hx hy
  case mul =>
    split
    · next hxy => simp only [Bool.and_eq_true] at hxy; rw [KnownBits.sound_isConst hx hxy.1, KnownBits.sound_isConst hy hxy.2]; exact KnownBits.sound_const _
    · split
      · exact kbMulConst_sound hx hy ‹_› (KnownBits.sound_top _)
      · split
        · rw [BitVec.mul_comm]; exact kbMulConst_sound hy hx ‹_› (KnownBits.sound_top _)
        · exact KnownBits.sound_top _
  case neg => rw [← BitVec.zero_sub]; exact KnownBits.sound_sub (KnownBits.sound_const 0#n.w) hx
  case and => exact KnownBits.sound_and hx hy
  case or => exact KnownBits.sound_or hx hy
  case xor => exact KnownBits.sound_xor hx hy
  case not => exact KnownBits.sound_not hx
  case shl => split; · rw [KnownBits.sound_isConst hy ‹_›]; exact KnownBits.sound_shl _ hx
              · exact KnownBits.sound_top _
  case lshr => split; · rw [KnownBits.sound_isConst hy ‹_›]; exact KnownBits.sound_lshr _ hx
               · exact KnownBits.sound_top _
  case zext => split; · exact KnownBits.sound_zext ‹_› hxa
               · exact KnownBits.sound_trunc (by omega) hxa
  case sext => exact KnownBits.sound_sext hxa
  case extract => exact KnownBits.sound_extract _ _ hxa
  case concat => exact KnownBits.sound_concatW hxa (n.b.kb_sound (n.w - n.aw) hb)
  case ite => cases ((n.c.val getV 1).getLsbD 0) <;> simpa using (by first | exact KnownBits.sound_join_right hy | exact KnownBits.sound_join_left hx)
  all_goals exact KnownBits.sound_top _

def runKB : List Node → Array PKB → Array PKB
  | [], acc => acc | n :: ns, acc => runKB ns (acc.push ⟨n.w, n.kb (getKB acc)⟩)

def Prog.knownBits (p : Prog) : Array PKB := runKB p.nodes.toList #[]

private theorem runKB_step (ns : List Node) (acc : Array PKB) :
    (runKB ns acc).size = acc.size + ns.length ∧ ∀ j < acc.size, getKB (runKB ns acc) j = getKB acc j := by
  induction ns generalizing acc with
  | nil => exact ⟨by simp [runKB], fun _ _ => rfl⟩
  | cons n ns ih =>
    simp only [runKB, List.length_cons]
    obtain ⟨hsz, hag⟩ := ih (acc.push ⟨n.w, n.kb (getKB acc)⟩)
    exact ⟨by simp [hsz]; omega, fun j hj => by rw [hag j (by simp; omega)]; simp [getKB, Array.getD, hj, show j < acc.size + 1 by omega, Array.getElem_push_lt hj]⟩

private theorem runKB_get (ns : List Node) (acc : Array PKB) (i : Nat) (hi : i < ns.length) :
    ∃ pre : Array PKB, pre.size = acc.size + i ∧ (∀ j < pre.size, getKB (runKB ns acc) j = getKB pre j) ∧
      getKB (runKB ns acc) (acc.size + i) = ⟨ns[i].w, ns[i].kb (getKB pre)⟩ := by
  induction ns generalizing acc i with
  | nil => cases hi
  | cons n ns ih =>
    cases i with
    | zero =>
      refine ⟨acc, by simp, (runKB_step (n :: ns) acc).2, ?_⟩
      simp only [runKB, Nat.add_zero, List.getElem_cons_zero]
      rw [(runKB_step ns _).2 acc.size (by simp)]; simp [getKB, Array.getD]
    | succ i' =>
      obtain ⟨pre, hsz, hag, hval⟩ := ih (acc.push ⟨n.w, n.kb (getKB acc)⟩) i' (by simpa using hi)
      exact ⟨pre, by simp at hsz; omega, hag, by simpa [runKB, Array.size_push, Nat.add_assoc, Nat.add_comm 1 i'] using hval⟩

theorem Prog.knownBits_sound (p : Prog) (hwf : p.wf = true) (env : Nat → Nat) :
    ∀ k < p.nodes.size, (getKB p.knownBits k).Sound (getA (p.vals env) k) := fun k => by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    obtain ⟨pre, hsz, hag, hval⟩ := runKB_get p.nodes.toList #[] k (by simpa using hk)
    simp only [Array.size_empty, Nat.zero_add] at hsz hval
    obtain ⟨ha_lt, hb_lt, _, _⟩ := p.wf_node hwf k hk
    rw [show getKB p.knownBits k = ⟨p.nodes[k].w, p.nodes[k].kb (getKB pre)⟩ by simpa [Prog.knownBits] using hval,
      p.vals_eq hwf env k hk]
    have hArg : ∀ {a : Arg}, a.before k = true → ∀ i, a = .node i → (getKB pre i).Sound (getA (p.vals env) i) :=
      fun ha i hi => by rw [hi] at ha; have := ProofUtil.arg_before_node_iff.mp ha; rw [← hag i (by omega)]; exact ih i this (by omega)
    exact ⟨rfl, Node.kb_sound p.nodes[k] k env (hArg ha_lt) (hArg hb_lt)⟩

theorem Prog.holds_of_knownBits (p : Prog) (hwf : p.wf = true)
    (h1 : (p.goal.kb (getKB p.knownBits) 1).oneMask = 1#1) : ∀ env, p.holds env := fun env =>
  ((KnownBits.sound_iff_bits _ _).mp (Arg.kb_sound _ _ fun i hi =>
    p.knownBits_sound hwf env i (ProofUtil.arg_before_node_iff.mp (hi ▸ p.wf_goal hwf)))).2 0 (by omega) (by rw [h1]; rfl)

end AIRLean.Symb
