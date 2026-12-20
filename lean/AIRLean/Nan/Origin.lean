import AIRLean.Sem.FloatProof
import AIRLean.Nan.Count

/-!
# The NaN/Inf origin of a process image

`nan.dispatch_origin` (`airlean nan-origin`) names, per process image, the first launch whose
inputs are exact and finite and whose output has NaN or Inf. Python reads the snapshots and
sends, per launch, what each binding shows (`Bind`); `origin` decides:

* `origin_named`: the launch named is the first in recording order that the rule accepts
  (`Qual`): judged (not Apple code, AIR available), an output holding NaN or Inf, clean inputs;
* `judge_clean`: clean inputs mean every binding the kernel may read (all but write-only ones and
  constant-space host parameters) has a known element type and an exact snapshot, and a float
  one holds no NaN or Inf;
* `judge_output`: each output named is a binding the kernel may write, of a float format, whose
  first changed NaN/Inf element is NaN or infinite in that format by `FloatSpec.unpack` (through
  `Sem.FloatProof.classify`) and differs from the element before the launch.

The NaN and Inf counts of the snapshots and the first changed element are `Nan/Count.lean`'s
(`count`, over the bytes Python reads from the snapshots); the element types and accesses come
from the kernel's AIR (`nan.binding_kinds`).
-/

namespace AIRLean.Nan
open AIRLean.IR (FKind)

/-- A binding's element type (`nan.binding_kinds`): a float format, integers, host parameters
(a constant-space struct, not checked), or unknown. -/
inductive Elem where
  | float (k : FKind) | packed (pk : PFKind) | int | param | unknown
  deriving DecidableEq, Repr

/-- The binding's declared access: write-only, read-write, or anything else (read). -/
inductive Acc where
  | read | write | readWrite
  deriving DecidableEq, Repr

/-- The output side of a binding the kernel may write, as a later snapshot shows it: NaN and
Inf counts among the elements whose bits changed, the first such element's bits after and
before the launch (before: none without an exact snapshot), and where it was seen. -/
structure Out where
  nan : Nat
  inf : Nat
  new : Option UInt64
  old : Option UInt64
  via : String
  deriving Repr

/-- One binding of a launch (`nan._observe`): NaN and Inf counts of its exact snapshot before
the launch (zero when not read or not exact) and its output (none when not seen). -/
structure Bind where
  index : Nat
  elem : Elem
  acc : Acc
  exact : Bool
  inNan : Nat
  inInf : Nat
  out : Option Out
  deriving Repr

/-- A launch: its sequence number, why it is not judged (Apple code, no AIR), its bindings. -/
structure Launch where
  seq : Nat
  skip : Option String
  binds : List Bind
  deriving Repr

def Elem.name : Elem → String
  | .float .half => "half" | .float .bfloat => "bfloat" | .float .double => "double"
  | .float .float => "float"
  | .packed pk => pk.name
  | .int => "int" | .param => "param" | .unknown => "unknown"

/-- The judgement of one launch: the outputs holding NaN or Inf (index, type, NaN count, Inf count, where seen),
why the inputs are not clean, the inputs holding NaN or Inf. -/
structure Judge where
  outputs : List (Nat × String × Nat × Nat × String)
  bad : List String
  nanIn : List Nat
  deriving Repr, DecidableEq

def Bind.reads (b : Bind) : Bool := b.elem != .param && b.acc != .write

def badOf (b : Bind) : List String :=
  if !b.reads then []
  else if b.elem == .unknown then [s!"binding {b.index} has no known element type"]
  else if !b.exact then [s!"binding {b.index} is not exact"] else []

def nanInOf (b : Bind) : List Nat :=
  match b.elem with
  | .float _ | .packed _ => if b.reads && b.exact && b.inNan + b.inInf > 0 then [b.index] else []
  | _ => []

open AIRLean.Sem.Float in
/-- The first changed NaN/Inf element is one: NaN or infinite in format `k`, and changed. -/
def witnessOk (k : FKind) (o : Out) : Bool :=
  match o.new with
  | some w => w.toNat < 2 ^ k.bits && (isNaN k w || isInf k w) && o.old != some w
  | none => false

/-- The first changed NaN/Inf element is one in packed format `pk` (`w < 256`), and changed. -/
def witnessOkPacked (pk : PFKind) (o : Out) : Bool :=
  match o.new with
  | some w => w.toNat < 256 && (pk.isNaN w || pk.isInf w) && o.old != some w
  | none => false

/-- The output a binding adds; an error when its first changed NaN/Inf element is not one. -/
def outsOf (b : Bind) : Except String (List (Nat × String × Nat × Nat × String)) :=
  match b.elem, b.out with
  | .float k, some o =>
    if b.acc == .read || o.nan + o.inf == 0 then pure []
    else if witnessOk k o then pure [(b.index, b.elem.name, o.nan, o.inf, o.via)]
    else throw s!"binding {b.index}: the first changed NaN/Inf element is not NaN or Inf"
  | .packed pk, some o =>
    if b.acc == .read || o.nan + o.inf == 0 then pure []
    else if witnessOkPacked pk o then pure [(b.index, b.elem.name, o.nan, o.inf, o.via)]
    else throw s!"binding {b.index}: the first changed NaN/Inf element is not NaN or Inf"
  | _, _ => pure []

def judge : List Bind → Except String Judge
  | [] => pure ⟨[], [], []⟩
  | b :: bs => do
    let o ← outsOf b
    let j ← judge bs
    pure ⟨o ++ j.outputs, badOf b ++ j.bad, nanInOf b ++ j.nanIn⟩

/-- The scan's state: launches judged, the first launch with NaN/Inf in an output that is not
the origin, the first with NaN/Inf in an exact input (sequence number and judgement). -/
structure St where
  judged : Nat
  firstOut : Option (Nat × Judge)
  firstIn : Option (Nat × Judge)

/-- `nan.dispatch_origin`'s loop over one process image's launches, in recording order; it
stops at the origin. -/
def scan (st : St) : List Launch → Except String (St × Option (Nat × Judge))
  | [] => pure (st, none)
  | l :: ls =>
    match l.skip with
    | some _ => scan st ls
    | none => do
      let j ← judge l.binds
      let st := { st with judged := st.judged + 1,
                          firstIn := st.firstIn <|> if j.nanIn.isEmpty then none else some (l.seq, j) }
      if j.outputs.isEmpty then scan st ls
      else if !(j.bad.isEmpty && j.nanIn.isEmpty) then
        scan { st with firstOut := st.firstOut <|> some (l.seq, j) } ls
      else pure (st, some (l.seq, j))

/-- The answer for an image: the scan, the first-input launch dropped unless before the origin. -/
def origin (ls : List Launch) : Except String (St × Option (Nat × Judge)) := do
  let (st, o) ← scan ⟨0, none, none⟩ ls
  let fi := match st.firstIn, o with
    | some (s, _), some (s', _) => if s ≥ s' then none else st.firstIn
    | x, _ => x
  return ({ st with firstIn := fi }, o)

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
