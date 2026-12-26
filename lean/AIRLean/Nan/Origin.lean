import AIRLean.Nan.OriginDefs
import AIRLean.Sem.FloatProof

/-!
# The NaN/Inf origin of a process image

Soundness theorems for `AIRLean.Nan.origin`: `origin_named`, `judge_clean`, and `judge_output`.
-/

namespace AIRLean.Nan
open AIRLean.IR (FKind)

def Qual (l : Launch) : Prop :=
  l.skip = none ∧ ∃ j, judge l.binds = .ok j ∧ j.outputs ≠ [] ∧ j.bad = [] ∧ j.nanIn = []

def FirstQual (ls : List Launch) (s : Nat) (j : Judge) : Prop :=
  ∃ pre l post, ls = pre ++ l :: post ∧ (∀ l' ∈ pre, ¬ Qual l') ∧ l.seq = s ∧
    l.skip = none ∧ judge l.binds = .ok j ∧ j.outputs ≠ [] ∧ j.bad = [] ∧ j.nanIn = []

theorem firstQual_cons {l : Launch} {ls : List Launch} {s : Nat} {j : Judge} (hq : ¬ Qual l)
    (h : FirstQual ls s j) : FirstQual (l :: ls) s j := by
  obtain ⟨pre, l', post, e, hpre, rest⟩ := h
  exact ⟨l :: pre, l', post, by simp [e], fun x hx => (List.mem_cons.1 hx).elim (· ▸ hq) (hpre x), rest⟩

theorem scan_origin {st st' : St} {ls : List Launch} {s : Nat} {j : Judge}
    (h : scan st ls = .ok (st', some (s, j))) : FirstQual ls s j := by
  induction ls generalizing st with
  | nil => simp [scan, pure, Except.pure] at h
  | cons l ls ih =>
    unfold scan at h; split at h
    · exact firstQual_cons (fun ⟨hs, _⟩ => by simp_all) (ih h)
    · rename_i hs
      cases hj : judge l.binds with
      | error _ => simp [hj, bind, Except.bind] at h
      | ok j' =>
        simp only [hj, bind, Except.bind] at h
        split at h
        · exact firstQual_cons (fun ⟨_, _, h1, _⟩ => by simp_all) (ih h)
        · split at h
          · exact firstQual_cons (fun ⟨_, _, h1, _⟩ => by simp_all) (ih h)
          · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
            obtain ⟨-, rfl, rfl⟩ := h
            exact ⟨[], l, ls, rfl, by simp, rfl, hs, hj, by simp_all, by simp_all, by simp_all⟩

theorem origin_named {ls : List Launch} {st : St} {s : Nat} {j : Judge}
    (h : origin ls = .ok (st, some (s, j))) : FirstQual ls s j := by
  unfold origin at h
  cases hs : scan ⟨0, none, none⟩ ls with
  | error _ => simp [hs, bind, Except.bind] at h
  | ok r =>
    obtain ⟨_, _⟩ := r
    simp only [hs, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h; exact scan_origin hs

theorem judge_cons {b : Bind} {bs : List Bind} {j : Judge} (h : judge (b :: bs) = .ok j) :
    ∃ o j', outsOf b = .ok o ∧ judge bs = .ok j' ∧
      j = ⟨o ++ j'.outputs, badOf b ++ j'.bad, nanInOf b ++ j'.nanIn⟩ := by
  simp only [judge, bind, Except.bind] at h
  cases h1 : outsOf b <;> cases h2 : judge bs <;> simp_all [pure, Except.pure]

theorem clean_one (b : Bind) (hb : badOf b = []) (hn : nanInOf b = []) (hr : b.reads = true) :
    b.elem ≠ .unknown ∧ b.exact = true ∧
      (∀ k, b.elem = .float k → b.inNan = 0 ∧ b.inInf = 0) ∧
      (∀ pk, b.elem = .packed pk → b.inNan = 0 ∧ b.inInf = 0) := by
  rcases b with ⟨i, e, a, x, n, f, o⟩
  simp only [badOf, nanInOf, Bind.reads] at hb hn hr ⊢
  cases e <;> cases x <;> simp_all <;> omega

theorem judge_clean {bs : List Bind} {j : Judge} (h : judge bs = .ok j) (hb : j.bad = [])
    (hn : j.nanIn = []) : ∀ b ∈ bs, b.reads = true →
      b.elem ≠ .unknown ∧ b.exact = true ∧
        (∀ k, b.elem = .float k → b.inNan = 0 ∧ b.inInf = 0) ∧
        (∀ pk, b.elem = .packed pk → b.inNan = 0 ∧ b.inInf = 0) := by
  induction bs generalizing j with
  | nil => simp
  | cons b bs ih =>
    obtain ⟨_, j', _, h2, rfl⟩ := judge_cons h
    simp only [List.append_eq_nil_iff] at hb hn
    intro b' hb'
    exact (List.mem_cons.1 hb').elim (· ▸ clean_one b hb.1 hn.1) (ih h2 hb.2 hn.2 b')

private theorem witness_branch_inv {b : Bind} {x : Out} {o : List (Nat × String × Nat × Nat × String)}
    {elem e : Nat × String × Nat × Nat × String} {msg : String} {ok : Bool}
    (h : (if b.acc == .read || x.nan + x.inf == 0 then (pure [] : Except String _)
          else if ok then pure [elem] else throw msg) = .ok o)
    (he : e ∈ o) :
    e = elem ∧ b.acc ≠ .read ∧ x.nan + x.inf > 0 ∧ ok = true := by
  split at h
  · simp_all [pure, Except.pure]
  · rename_i hc; split at h
    · simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      simp only [List.mem_singleton] at he
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hc
      exact ⟨he, hc.1, by omega, ‹_›⟩
    · cases h

theorem outsOf_mem {b : Bind} {o : List (Nat × String × Nat × Nat × String)} (h : outsOf b = .ok o)
    {e} (he : e ∈ o) : b.index = e.1 ∧ b.acc ≠ .read ∧
      ((∃ k x w, b.elem = .float k ∧
        b.out = some x ∧ x.new = some w ∧ x.old ≠ some w ∧ x.nan + x.inf > 0 ∧
        (Sem.FloatSpec.unpack k w = .notANumber ∨ ∃ s, Sem.FloatSpec.unpack k w = .infinity s)) ∨
       (∃ pk x w, b.elem = .packed pk ∧
        b.out = some x ∧ x.new = some w ∧ x.old ≠ some w ∧ x.nan + x.inf > 0 ∧
        (pk.isNaN w = true ∨ pk.isInf w = true))) := by
  unfold outsOf at h; dsimp only at h
  split at h
  · rename_i x ok hok
    obtain ⟨rfl, hacc, hpos, hw⟩ := witness_branch_inv h he
    split at hok <;> cases hok
    · rename_i _ _ k hel hout
      simp only [witnessOk] at hw; split at hw <;> (try cases hw)
      rename_i w hnew
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne, ne_eq] at hw
      refine ⟨rfl, hacc, .inl ⟨k, x, w, hel, hout, hnew, hw.2, hpos, ?_⟩⟩
      rcases Sem.FloatProof.classify (Sem.FloatProof.fits k) w hw.1.1 with
        ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, n, i, -⟩ | ⟨-, -, -, -, n, i, -⟩ <;> simp_all
    · rename_i _ _ pk hel hout
      simp only [witnessOkPacked] at hw; split at hw <;> (try cases hw)
      rename_i w hnew
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne, ne_eq] at hw
      exact ⟨rfl, hacc, .inr ⟨pk, x, w, hel, hout, hnew, hw.2, hpos, hw.1.2⟩⟩
  · simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; simp at he

theorem judge_output {bs : List Bind} {j : Judge} (h : judge bs = .ok j) {e} (he : e ∈ j.outputs) :
    ∃ b ∈ bs, b.index = e.1 ∧ b.acc ≠ .read ∧
      ((∃ k x w, b.elem = .float k ∧ b.out = some x ∧
        x.new = some w ∧ x.old ≠ some w ∧ x.nan + x.inf > 0 ∧
        (Sem.FloatSpec.unpack k w = .notANumber ∨ ∃ s, Sem.FloatSpec.unpack k w = .infinity s)) ∨
       (∃ pk x w, b.elem = .packed pk ∧ b.out = some x ∧
        x.new = some w ∧ x.old ≠ some w ∧ x.nan + x.inf > 0 ∧
        (pk.isNaN w = true ∨ pk.isInf w = true))) := by
  induction bs generalizing j with
  | nil => simp only [judge, pure, Except.pure, Except.ok.injEq] at h; subst h; simp at he
  | cons b bs ih =>
    obtain ⟨_, j', h1, h2, rfl⟩ := judge_cons h
    rcases List.mem_append.1 he with he | he
    · exact ⟨b, List.mem_cons_self .., outsOf_mem h1 he⟩
    · obtain ⟨b', hb', rest⟩ := ih h2 he; exact ⟨b', List.mem_cons_of_mem _ hb', rest⟩

end AIRLean.Nan
