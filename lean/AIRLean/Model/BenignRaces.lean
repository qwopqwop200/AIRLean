import AIRLean.Model.Epoch

/-! # Benign-race rules: merged word snapshots (`flush_sound`, `pairwise_sound`, `word_snap_unsound`) and test-and-set (`tas_final`) -/

namespace AIRLean.BenignRaces
open AIRLean.Epoch (upd upd_same upd_other)

section Word
variable {T β V : Type} [DecidableEq T]

structure Ev (T β V : Type) where
  t : T
  W : β → Bool
  val : β → V

structure Rec (β V : Type) where
  mask : β → Bool
  snap : β → V

def mem (m0 : β → V) : List (Ev T β V) → β → V
  | [] => m0
  | e :: es => fun i => if e.W i then e.val i else mem m0 es i

def recOld (m0 : β → V) (t : T) : List (Ev T β V) → Rec β V
  | [] => ⟨fun _ => false, m0⟩
  | e :: es => if e.t = t then ⟨fun i => e.W i || (recOld m0 t es).mask i, mem m0 (e :: es)⟩ else recOld m0 t es

def recNew (m0 : β → V) (t : T) : List (Ev T β V) → Rec β V
  | [] => ⟨fun _ => false, m0⟩
  | e :: es =>
    if e.t = t then
      ⟨fun i => e.W i || (recNew m0 t es).mask i,
       fun i => if (recNew m0 t es).mask i && !e.W i then (recNew m0 t es).snap i else mem m0 (e :: es) i⟩
    else recNew m0 t es

def lastVal (t : T) (i : β) : List (Ev T β V) → Option V
  | [] => none
  | e :: es => if e.t = t ∧ e.W i = true then some (e.val i) else lastVal t i es

def Interleaving (tr tr' : List (Ev T β V)) : Prop :=
  ∀ t, tr.filter (fun e => decide (e.t = t)) = tr'.filter (fun e => decide (e.t = t))

def AgreeLast (tr : List (Ev T β V)) : Prop :=
  ∀ t t' i v v', lastVal t i tr = some v → lastVal t' i tr = some v' → v = v'

def FlushOK (R : T → Rec β V) : Prop :=
  ∀ t t' i, (R t).mask i = true → (R t').mask i = true → (R t).snap i = (R t').snap i

def PairOK (m0 : β → V) : List (Ev T β V) → Prop
  | [] => True
  | e :: es => (∀ t, t ≠ e.t → ∀ i, e.W i = true → (recNew m0 t es).mask i = true →
      (recNew m0 t es).snap i = e.val i) ∧ PairOK m0 es

theorem recNew_last (m0 : β → V) (t : T) (i : β) : ∀ tr : List (Ev T β V),
    ((recNew m0 t tr).mask i = true → lastVal t i tr = some ((recNew m0 t tr).snap i)) ∧
    ((recNew m0 t tr).mask i = false → lastVal t i tr = none)
  | [] => by simp [recNew, lastVal]
  | e :: es => by
    have ih := recNew_last m0 t i es
    by_cases he : e.t = t
    · by_cases hw : e.W i = true
      · simp [recNew, lastVal, he, hw, mem]
      · have hw' : e.W i = false := by simpa using hw
        simp only [recNew, lastVal, he, hw', ite_true, Bool.false_or, Bool.not_false, Bool.and_true]
        exact ⟨fun h => by simp only [h, ite_true]; exact ih.1 h, ih.2⟩
    · simp only [recNew, lastVal, he, false_and, ite_false]; exact ih

theorem lastVal_filter (t : T) (i : β) : ∀ tr : List (Ev T β V),
    lastVal t i tr = lastVal t i (tr.filter (fun e => decide (e.t = t)))
  | [] => rfl
  | e :: es => by
    by_cases he : e.t = t
    · simp only [List.filter, he, decide_true, lastVal, true_and]; rw [← lastVal_filter t i es]
    · simp only [List.filter, he, decide_false, lastVal, false_and, ite_false]; exact lastVal_filter t i es

theorem interleaving_lastVal {tr tr' : List (Ev T β V)} (h : Interleaving tr tr') (t : T) (i : β) :
    lastVal t i tr = lastVal t i tr' := by rw [lastVal_filter, h t, ← lastVal_filter]

theorem mem_of_agree (m0 : β → V) (i : β) (v : V) : ∀ tr : List (Ev T β V),
    (∀ t, lastVal t i tr = none ∨ lastVal t i tr = some v) →
    mem m0 tr i = v ∨ (mem m0 tr i = m0 i ∧ ∀ t, lastVal t i tr = none)
  | [], _ => .inr ⟨rfl, fun _ => rfl⟩
  | e :: es, h => by
    by_cases hw : e.W i = true
    · left; have := h e.t; simp only [lastVal, hw, and_self, ite_true] at this
      simp only [mem, hw, ite_true]; exact Option.some.inj (this.resolve_left (by simp))
    · have hw' : e.W i = false := by simpa using hw
      simp only [mem, lastVal, hw', Bool.false_eq_true, and_false, ite_false] at h ⊢
      exact mem_of_agree m0 i v es h

theorem final_unique_of_agree (m0 : β → V) {tr tr' : List (Ev T β V)}
    (hag : AgreeLast tr) (hil : Interleaving tr tr') : mem m0 tr = mem m0 tr' := funext fun i => by
  by_cases hex : ∃ t v, lastVal t i tr = some v
  · obtain ⟨t0, v, h0⟩ := hex
    have hall : ∀ t, lastVal t i tr = none ∨ lastVal t i tr = some v := fun t => by
      cases hl : lastVal t i tr with | none => exact .inl rfl | some w => exact .inr (by rw [hag t t0 i w v hl h0])
    have h0' : lastVal t0 i tr' = some v := interleaving_lastVal hil t0 i ▸ h0
    have h1 := (mem_of_agree m0 i v tr hall).resolve_right fun ⟨_, hn⟩ => by rw [hn t0] at h0; cases h0
    have h2 := (mem_of_agree m0 i v tr' fun t => interleaving_lastVal hil t i ▸ hall t).resolve_right fun ⟨_, hn⟩ => by rw [hn t0] at h0'; cases h0'
    rw [h1, h2]
  · have hn : ∀ t, lastVal t i tr = none := fun t => by
      cases hl : lastVal t i tr with | none => rfl | some w => exact absurd ⟨t, w, hl⟩ hex
    have h1 := (mem_of_agree m0 i (m0 i) tr fun t => .inl (hn t)).elim id (·.1)
    have h2 := (mem_of_agree m0 i (m0 i) tr' fun t => .inl (interleaving_lastVal hil t i ▸ hn t)).elim id (·.1)
    rw [h1, h2]

theorem mask_of_lastVal {m0 : β → V} {t : T} {i : β} {tr : List (Ev T β V)} {v : V}
    (h : lastVal t i tr = some v) : (recNew m0 t tr).mask i = true ∧ (recNew m0 t tr).snap i = v := by
  have hl := recNew_last m0 t i tr
  cases hm : (recNew m0 t tr).mask i with
  | false => rw [hl.2 hm] at h; cases h
  | true => rw [hl.1 hm] at h; exact ⟨rfl, Option.some.inj h⟩

theorem flush_sound (m0 : β → V) (tr : List (Ev T β V))
    (h : FlushOK (fun t => recNew m0 t tr)) : AgreeLast tr := fun t t' i _ _ hv hv' => by
  obtain ⟨hm, hs⟩ := mask_of_lastVal (m0 := m0) hv; obtain ⟨hm', hs'⟩ := mask_of_lastVal (m0 := m0) hv'
  rw [← hs, ← hs', h t t' i hm hm']

theorem pairwise_sound (m0 : β → V) : ∀ tr : List (Ev T β V), PairOK m0 tr → AgreeLast tr
  | [] => fun _ _ _ _ _ _ h _ => by simp [lastVal] at h
  | e :: es => fun ⟨hp, hrest⟩ => by
    have ih := pairwise_sound m0 es hrest
    have key : ∀ t i v, lastVal t i (e :: es) = some v →
        (t = e.t ∧ e.W i = true ∧ v = e.val i) ∨ (lastVal t i es = some v ∧ ¬(e.t = t ∧ e.W i = true)) := fun t i v h => by
      simp only [lastVal] at h
      by_cases hc : e.t = t ∧ e.W i = true
      · simp only [hc, and_self, ite_true] at h; exact .inl ⟨hc.1.symm, hc.2, (Option.some.inj h).symm⟩
      · simp only [hc, ite_false] at h; exact .inr ⟨h, hc⟩
    have cross : ∀ t i v, t ≠ e.t → e.W i = true → lastVal t i es = some v → v = e.val i := fun t i _ hne hw h => by
      obtain ⟨hm, hs⟩ := mask_of_lastVal (m0 := m0) h; rw [← hs]; exact hp t hne i hw hm
    intro t t' i v v' hv hv'
    rcases key t i v hv with ⟨_, hw, rfl⟩ | ⟨h1, hn1⟩ <;> rcases key t' i v' hv' with ⟨_, hw', rfl⟩ | ⟨h2, hn2⟩
    · rfl
    · exact (cross t' i v' (fun he => hn2 ⟨he.symm, hw⟩) hw h2).symm
    · exact cross t i v (fun he => hn1 ⟨he.symm, hw'⟩) hw' h1
    · exact ih t t' i v v' h1 h2

namespace Example
def b0 (t : Bool) (v : Nat) : Ev Bool Bool Nat := ⟨t, fun i => !i, fun _ => v⟩
def b1 (t : Bool) : Ev Bool Bool Nat := ⟨t, fun i => i, fun _ => 3⟩
def run : List (Ev Bool Bool Nat) := [b1 true, b1 false, b0 true 1, b0 false 0]
def other : List (Ev Bool Bool Nat) := [b1 true, b1 false, b0 false 0, b0 true 1]
end Example

theorem word_snap_unsound :
    FlushOK (fun t => recOld (fun _ => 0) t Example.run) ∧ Interleaving Example.run Example.other ∧
    mem (fun _ => 0) Example.run false = 1 ∧ mem (fun _ => 0) Example.other false = 0 :=
  ⟨fun t t' i _ _ => by cases t <;> cases t' <;> cases i <;> decide, fun t => by cases t <;> rfl, rfl, rfl⟩

theorem word_snap_fixed : ¬ FlushOK (fun t => recNew (fun _ => 0) t Example.run) :=
  fun h => absurd (h false true false rfl rfl) (by decide)

end Word

section TAS
variable {ι V : Type} [DecidableEq ι] (p : V → Bool) (K : V) (ids : List ι)

inductive Pc where | start | chk (b : Bool) | done deriving DecidableEq

abbrev TConf (ι V : Type) := (ι → Pc) × V

inductive TStep : TConf ι V → TConf ι V → Prop
  | load {S : ι → Pc} {x : V} {i : ι} : i ∈ ids → S i = .start → TStep (S, x) (upd S i (.chk (p x)), x)
  | store {S : ι → Pc} {x : V} {i : ι} : i ∈ ids → S i = .chk true → TStep (S, x) (upd S i .done, K)
  | skip {S : ι → Pc} {x : V} {i : ι} : i ∈ ids → S i = .chk false → TStep (S, x) (upd S i .done, x)

inductive TReach : TConf ι V → TConf ι V → Prop
  | refl (c) : TReach c c
  | tail {c d e} : TReach c d → TStep p K ids d e → TReach c e

def TInv (x0 : V) (c : TConf ι V) : Prop :=
  (∀ i, i ∉ ids → c.1 i = .start) ∧
  (p x0 = false → c.2 = x0 ∧ ∀ i, c.1 i ≠ .chk true) ∧
  (p x0 = true → c.2 = K ∨ (c.2 = x0 ∧ ∀ i, c.1 i = .start ∨ c.1 i = .chk true))

variable {p K ids}

theorem tinv_step {x0 : V} {c d : TConf ι V} (h : TInv p K ids x0 c) (hs : TStep p K ids c d) :
    TInv p K ids x0 d := by
  obtain ⟨hoff, hf, ht⟩ := h
  cases hs with | load hi hst | store hi hst | skip hi hst => dsimp only at hoff hf ht ⊢; grind [TInv, upd]

theorem tinv_reach {x0 : V} {c : TConf ι V} (h : TReach p K ids ((fun _ => .start), x0) c) :
    TInv p K ids x0 c := by
  induction h with
  | refl => exact ⟨fun _ _ => rfl, fun _ => ⟨rfl, fun _ => by simp⟩, fun _ => .inr ⟨rfl, fun _ => .inl rfl⟩⟩
  | tail _ hs ih => exact tinv_step ih hs

theorem tas_final {x0 : V} {c : TConf ι V} (hne : ids ≠ [])
    (h : TReach p K ids ((fun _ => .start), x0) c) (hdone : ∀ i ∈ ids, c.1 i = .done) :
    c = ((fun i => if i ∈ ids then .done else .start), if p x0 then K else x0) := by
  obtain ⟨hoff, hf, ht⟩ := tinv_reach h; obtain ⟨S, x⟩ := c; dsimp only at hoff hf ht hdone
  refine Prod.ext (funext fun i => by by_cases hi : i ∈ ids <;> simp [hi, hdone, hoff]) ?_
  cases hp : p x0
  · simpa using (hf hp).1
  · rcases ht hp with hx | ⟨_, hall⟩
    · simpa using hx
    · obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil ids hne; rcases hall i with h' | h' <;> rw [hdone i hi] at h' <;> cases h'

theorem tas_old_value_differs :
    TReach (fun x : Nat => x == 0) 1 [false, true] ((fun _ => .start), 0)
      (upd (upd (fun _ => .start) false (.chk true)) true (.chk true), 0) ∧
    TReach (fun x : Nat => x == 0) 1 [false, true] ((fun _ => .start), 0)
      (upd (upd (upd (fun _ => .start) true (.chk true)) true .done) false (.chk false), 1) :=
  ⟨.tail (.tail (.refl _) (.load (i := false) (by simp) rfl)) (.load (i := true) (by simp) rfl),
   .tail (.tail (.tail (.refl _) (.load (i := true) (by simp) rfl)) (.store (i := true) (by simp) rfl)) (.load (i := false) (by simp) rfl)⟩

end TAS

end AIRLean.BenignRaces
