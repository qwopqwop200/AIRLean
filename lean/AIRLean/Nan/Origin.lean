import AIRLean.Nan.OriginDefs
import AIRLean.Sem.FloatProof

/-!
# The NaN/Inf origin of a process image

`airlean nan-origin` (`Cmd.NanCheck`) names, per process image, the first launch whose
inputs are exact and finite and whose output has NaN or Inf. `AIRLean.Rec` / `Cmd.NanCheck` reads
the snapshots and passes, per launch, what each binding shows (`Bind`); `origin` decides:

* `origin_named`: the launch named is the first in recording order that the rule accepts
  (`Qual`): judged (not Apple code, AIR available), an output holding NaN or Inf, clean inputs;
* `judge_clean`: clean inputs mean every binding the kernel may read (all but write-only ones and
  constant-space host parameters) has a known element type and an exact snapshot, and a float
  one holds no NaN or Inf;
* `judge_output`: each output named is a binding the kernel may write, of a float format, whose
  first changed NaN/Inf element is NaN or infinite in that format by `FloatSpec.unpack` (through
  `Sem.FloatProof.classify`) and differs from the element before the launch.

The NaN and Inf counts of the snapshots and the first changed element are `Nan/Count.lean`'s
(`count`, over the bytes read from `AIRLean.Rec` snapshots); the element types and accesses come
from the kernel's AIR (`AIRLean.Verdict.AirInfo` / `Cmd.NanCheck`).
-/

namespace AIRLean.Nan
open AIRLean.IR (FKind)

/-- A launch the origin rule accepts: judged, an output holding NaN or Inf, clean inputs. -/
def Qual (l : Launch) : Prop :=
  l.skip = none ∧ ∃ j, judge l.binds = .ok j ∧ j.outputs ≠ [] ∧ j.bad = [] ∧ j.nanIn = []

/-- `l` (sequence number `s`, judgement `j`) is the first launch of `ls` the rule accepts. -/
def FirstQual (ls : List Launch) (s : Nat) (j : Judge) : Prop :=
  ∃ pre l post, ls = pre ++ l :: post ∧ (∀ l' ∈ pre, ¬ Qual l') ∧ l.seq = s ∧
    l.skip = none ∧ judge l.binds = .ok j ∧ j.outputs ≠ [] ∧ j.bad = [] ∧ j.nanIn = []

theorem firstQual_cons {l : Launch} {ls : List Launch} {s : Nat} {j : Judge} (hq : ¬ Qual l)
    (h : FirstQual ls s j) : FirstQual (l :: ls) s j := by
  obtain ⟨pre, l', post, e, hpre, rest⟩ := h
  refine ⟨l :: pre, l', post, by simp [e], ?_, rest⟩
  intro x hx
  rcases List.mem_cons.1 hx with rfl | hx
  · exact hq
  · exact hpre x hx

theorem scan_origin {st st' : St} {ls : List Launch} {s : Nat} {j : Judge}
    (h : scan st ls = .ok (st', some (s, j))) : FirstQual ls s j := by
  induction ls generalizing st with
  | nil => simp [scan, pure, Except.pure] at h
  | cons l ls ih =>
    unfold scan at h
    split at h
    · exact firstQual_cons (fun ⟨hs, _⟩ => by simp_all) (ih h)
    · rename_i hs
      cases hj : judge l.binds with
      | error e => simp [hj, bind, Except.bind] at h
      | ok j' =>
        simp only [hj, bind, Except.bind] at h
        split at h
        · rename_i ho
          exact firstQual_cons (fun ⟨_, j'', h1, h2, _⟩ => by simp_all) (ih h)
        · split at h
          · rename_i ho hc
            refine firstQual_cons (fun ⟨_, j'', h1, _, h3, h4⟩ => ?_) (ih h)
            simp only [hj, Except.ok.injEq] at h1; subst h1
            simp_all
          · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
            obtain ⟨-, rfl, rfl⟩ := h
            rename_i ho hc
            exact ⟨[], l, ls, rfl, by simp, rfl, hs, hj, by simpa using ho, by simp_all, by simp_all⟩

/-- **origin.** The launch named the origin is the first in recording order that the rule
accepts: no earlier launch is judged with a NaN/Inf output and clean inputs. -/
theorem origin_named {ls : List Launch} {st : St} {s : Nat} {j : Judge}
    (h : origin ls = .ok (st, some (s, j))) : FirstQual ls s j := by
  unfold origin at h
  cases hs : scan ⟨0, none, none⟩ ls with
  | error e => simp [hs, bind, Except.bind] at h
  | ok r =>
    obtain ⟨st₀, o⟩ := r
    simp only [hs, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact scan_origin hs

theorem judge_cons {b : Bind} {bs : List Bind} {j : Judge} (h : judge (b :: bs) = .ok j) :
    ∃ o j', outsOf b = .ok o ∧ judge bs = .ok j' ∧
      j = ⟨o ++ j'.outputs, badOf b ++ j'.bad, nanInOf b ++ j'.nanIn⟩ := by
  simp only [judge, bind, Except.bind] at h
  cases h1 : outsOf b with
  | error e => simp [h1] at h
  | ok o =>
    cases h2 : judge bs with
    | error e => simp [h1, h2] at h
    | ok j' =>
      simp only [h1, h2, pure, Except.pure, Except.ok.injEq] at h
      exact ⟨o, j', rfl, rfl, h.symm⟩

theorem clean_one (b : Bind) (hb : badOf b = []) (hn : nanInOf b = []) (hr : b.reads = true) :
    b.elem ≠ .unknown ∧ b.exact = true ∧
      (∀ k, b.elem = .float k → b.inNan = 0 ∧ b.inInf = 0) ∧
      (∀ pk, b.elem = .packed pk → b.inNan = 0 ∧ b.inInf = 0) := by
  rcases b with ⟨i, e, a, x, n, f, o⟩
  simp only [badOf, nanInOf, Bind.reads] at hb hn hr ⊢
  cases e <;> cases x <;> simp_all <;> omega

/-- **origin, inputs.** A judgement without bad or NaN/Inf inputs means every binding the kernel
may read (all but write-only ones and host parameters) has a known element type and an exact
snapshot, and a float or packed-float one holds no NaN or Inf. -/
theorem judge_clean {bs : List Bind} {j : Judge} (h : judge bs = .ok j) (hb : j.bad = [])
    (hn : j.nanIn = []) : ∀ b ∈ bs, b.reads = true →
      b.elem ≠ .unknown ∧ b.exact = true ∧
        (∀ k, b.elem = .float k → b.inNan = 0 ∧ b.inInf = 0) ∧
        (∀ pk, b.elem = .packed pk → b.inNan = 0 ∧ b.inInf = 0) := by
  induction bs generalizing j with
  | nil => simp
  | cons b bs ih =>
    obtain ⟨o, j', h1, h2, rfl⟩ := judge_cons h
    simp only [List.append_eq_nil_iff] at hb hn
    intro b' hb'
    rcases List.mem_cons.1 hb' with rfl | hb'
    · exact clean_one b' hb.1 hn.1
    · exact ih h2 hb.2 hn.2 b' hb'

theorem outsOf_mem {b : Bind} {o : List (Nat × String × Nat × Nat × String)} (h : outsOf b = .ok o)
    {e} (he : e ∈ o) : b.index = e.1 ∧ b.acc ≠ .read ∧
      ((∃ k x w, b.elem = .float k ∧
        b.out = some x ∧ x.new = some w ∧ x.old ≠ some w ∧ x.nan + x.inf > 0 ∧
        (Sem.FloatSpec.unpack k w = .notANumber ∨ ∃ s, Sem.FloatSpec.unpack k w = .infinity s)) ∨
       (∃ pk x w, b.elem = .packed pk ∧
        b.out = some x ∧ x.new = some w ∧ x.old ≠ some w ∧ x.nan + x.inf > 0 ∧
        (pk.isNaN w = true ∨ pk.isInf w = true))) := by
  unfold outsOf at h
  split at h
  · rename_i k x hel hout
    split at h
    · simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; simp at he
    · rename_i hc
      split at h
      · rename_i hw
        simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
        simp only [List.mem_singleton] at he; subst he
        simp only [witnessOk] at hw
        split at hw
        · rename_i w hnew
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne, ne_eq] at hw
          obtain ⟨⟨hlt, hc'⟩, hold⟩ := hw
          simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hc
          refine ⟨rfl, hc.1, .inl ⟨k, x, w, hel, hout, hnew, hold, by omega, ?_⟩⟩
          rcases Sem.FloatProof.classify (Sem.FloatProof.fits k) w hlt with
            ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, n, i, -⟩ | ⟨-, -, -, -, n, i, -⟩
          · exact .inl h
          · exact .inr ⟨_, h⟩
          · simp_all
          · simp_all
        · cases hw
      · cases h
  · rename_i pk x hel hout
    split at h
    · simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; simp at he
    · rename_i hc
      split at h
      · rename_i hw
        simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
        simp only [List.mem_singleton] at he; subst he
        simp only [witnessOkPacked] at hw
        split at hw
        · rename_i w hnew
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne, ne_eq] at hw
          obtain ⟨⟨_, hc'⟩, hold⟩ := hw
          simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hc
          exact ⟨rfl, hc.1, .inr ⟨pk, x, w, hel, hout, hnew, hold, by omega, hc'⟩⟩
        · cases hw
      · cases h
  · simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; simp at he

/-- **origin, outputs.** Each output of a judgement is a binding the kernel may write, of a float
or packed-float format, whose first changed NaN/Inf element is NaN or infinite in its format
and differs from the element before the launch. -/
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
    obtain ⟨o, j', h1, h2, rfl⟩ := judge_cons h
    rcases List.mem_append.1 he with he | he
    · exact ⟨b, List.mem_cons_self .., outsOf_mem h1 he⟩
    · obtain ⟨b', hb', rest⟩ := ih h2 he
      exact ⟨b', List.mem_cons_of_mem _ hb', rest⟩

end AIRLean.Nan
