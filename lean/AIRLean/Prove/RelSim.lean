import AIRLean.Prove.RelSimDefs
import AIRLean.Prove.LoopSummary
import AIRLean.Prove.SweepDisjoint

namespace AIRLean.Prove.RelSim
open AIRLean.Prove.LoopSummary AIRLean.Prove.SweepDisjoint

/-! ## Part 1: ISA/AIR-Generic Program Logic & Execution Relations -/

section Core
variable {σ : Type}

inductive Reach (step : σ → σ → Prop) (inD : σ → Prop) (Q : σ → Prop) : σ → Prop
  | done {s : σ} : Q s → Reach step inD Q s
  | step {s : σ} : inD s → (∃ s', step s s') → (∀ s', step s s' → Reach step inD Q s') → Reach step inD Q s

def Exec (step : σ → σ → Prop) (inD : σ → Prop) (Q : σ → Prop) (s : σ) : Prop :=
  Reach step inD (fun u => ¬ inD u ∧ Q u) s

namespace Reach

theorem mono {step : σ → σ → Prop} {inD : σ → Prop} {Q Q' : σ → Prop}
    (hq : ∀ s, Q s → Q' s) {s : σ} (h : Reach step inD Q s) : Reach step inD Q' s := by
  induction h with | done hq' => exact .done (hq _ hq') | step hd hex _ ih => exact .step hd hex ih

theorem trans {step : σ → σ → Prop} {inD : σ → Prop} {Q₁ Q₂ : σ → Prop} {s : σ}
    (h : Reach step inD Q₁ s) (k : ∀ s', Q₁ s' → Reach step inD Q₂ s') : Reach step inD Q₂ s := by
  induction h with | done hq => exact k _ hq | step hd hex _ ih => exact .step hd hex ih

theorem one {step : σ → σ → Prop} {inD : σ → Prop} {Q : σ → Prop} {s : σ}
    (hd : inD s) (hex : ∃ s', step s s') (h : ∀ s', step s s' → Q s') : Reach step inD Q s :=
  .step hd hex (fun s' h' => .done (h s' h'))

theorem wf {step : σ → σ → Prop} {inD : σ → Prop} {α : Type} {r : α → α → Prop}
    (hwf : WellFounded r) {Q : σ → Prop} (G : α → σ → Prop)
    (h : ∀ a s, G a s → Reach step inD (fun s' => Q s' ∨ ∃ a', G a' s' ∧ r a' a) s) :
    ∀ a s, G a s → Reach step inD Q s := by
  intro a; induction a using hwf.induction with
  | _ a ih =>
    intro s hs; refine trans (h a s hs) ?_
    rintro s' (hq | ⟨a', hg, hr⟩)
    · exact .done hq
    · exact ih a' hr s' hg

theorem lift {step step' : σ → σ → Prop} {inD inD' : σ → Prop} {Q : σ → Prop} {s : σ}
    (h : Reach step inD Q s) (hD : ∀ s, inD s → inD' s)
    (hs : ∀ s s', step s s' → step' s s')
    (hdet : ∀ s s', inD s → (∃ s1, step s s1) → step' s s' → step s s') : Reach step' inD' Q s := by
  induction h with
  | done hq => exact .done hq
  | step hd hex _ ih =>
    obtain ⟨s1, h1⟩ := hex
    exact .step (hD _ hd) ⟨s1, hs _ _ h1⟩ (fun s' h' => ih s' (hdet _ _ hd ⟨s1, h1⟩ h'))

theorem widen {step : σ → σ → Prop} {small large post : σ → Prop} {s : σ}
    (run : Reach step small post s) (inside : ∀ u, small u → large u) : Reach step large post s :=
  run.lift inside (fun _ _ h => h) (fun _ _ _ _ h => h)

end Reach

namespace Exec
theorem mono {step : σ → σ → Prop} {inD : σ → Prop} {Q Q' : σ → Prop}
    (hq : ∀ s, Q s → Q' s) {s : σ} (h : Exec step inD Q s) : Exec step inD Q' s :=
  Reach.mono (fun _ ⟨hf, h⟩ => ⟨hf, hq _ h⟩) h
end Exec

inductive Run (step : σ → σ → Prop) (inD : σ → Prop) : σ → σ → Prop
  | done {s : σ} : ¬ inD s → Run step inD s s
  | step {s s₁ s' : σ} : inD s → step s s₁ → Run step inD s₁ s' → Run step inD s s'

inductive Steps (step : σ → σ → Prop) (inD : σ → Prop) : σ → σ → Prop
  | refl (s : σ) : Steps step inD s s
  | step {s s₁ s' : σ} : inD s → step s s₁ → Steps step inD s₁ s' → Steps step inD s s'

theorem Steps.trans {step : σ → σ → Prop} {inD : σ → Prop} {s t u : σ}
    (h1 : Steps step inD s t) (h2 : Steps step inD t u) : Steps step inD s u := by
  induction h1 with | refl => exact h2 | step hd hs _ ih => exact .step hd hs (ih h2)

def Det (step : σ → σ → Prop) (inD : σ → Prop) : Prop :=
  ∀ s a b, inD s → step s a → step s b → a = b

theorem Steps.reach_eq {step : σ → σ → Prop} {inD : σ → Prop} {s t : σ}
    (path : Steps step inD s t) (det : Det step inD) : Reach step inD (· = t) s := by
  induction path with
  | refl => exact .done rfl
  | step hd hs _ ih => exact .step hd ⟨_, hs⟩ (fun _ next => det _ _ _ hd hs next ▸ ih)

def PartialEquiv (stepL : σ → σ → Prop) (inL : σ → Prop) (stepR : σ → σ → Prop)
    (inR : σ → Prop) (enterL enterR : σ → σ) (pre : σ → Prop) (obs : σ → σ → σ → Prop) : Prop :=
  ∀ s sL sR, pre s → Run stepL inL (enterL s) sL → Run stepR inR (enterR s) sR → obs s sL sR

def PartialRefine (stepL stepR : σ → σ → Prop) (inL inR : σ → Prop)
    (obs : σ → σ → Prop) (l0 r0 : σ) : Prop :=
  ∀ r, Run stepR inR r0 r → ∃ l, Run stepL inL l0 l ∧ obs l r

def TermPres (stepL stepR : σ → σ → Prop) (inL inR : σ → Prop) (l0 r0 : σ) : Prop :=
  Exec stepL inL (fun _ => True) l0 → Exec stepR inR (fun _ => True) r0

def TotalRefine (stepL stepR : σ → σ → Prop) (inL inR : σ → Prop)
    (obs : σ → σ → Prop) (l0 r0 : σ) : Prop :=
  PartialRefine stepL stepR inL inR obs l0 r0 ∧ TermPres stepL stepR inL inR l0 r0

def CondTotalRefine (stepL stepR : σ → σ → Prop) (inL inR : σ → Prop)
    (obs : σ → σ → Prop) (l0 r0 : σ) : Prop :=
  Exec stepL inL (fun _ => True) l0 → Exec stepR inR (fun r => ∃ l, Run stepL inL l0 l ∧ obs l r) r0

namespace Run
variable {step : σ → σ → Prop} {inD : σ → Prop}

inductive N (step : σ → σ → Prop) (inD : σ → Prop) : Nat → σ → σ → Prop
  | done {s : σ} : ¬ inD s → N step inD 0 s s
  | step {n : Nat} {s s₁ s' : σ} : inD s → step s s₁ → N step inD n s₁ s' → N step inD (n + 1) s s'

theorem toN {s s' : σ} (h : Run step inD s s') : ∃ n, N step inD n s s' := by
  induction h with
  | done hf => exact ⟨0, .done hf⟩
  | step hd hs _ ih => obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, .step hd hs hn⟩

theorem ofN {n : Nat} {s s' : σ} (h : N step inD n s s') : Run step inD s s' := by
  induction h with | done hf => exact .done hf | step hd hs _ ih => exact .step hd hs ih

theorem N.final {n : Nat} {s s' : σ} (h : N step inD n s s') (hf : ¬ inD s) : s' = s := by
  cases h with | done _ => rfl | step hd _ _ => exact absurd hd hf

theorem end_not_in {s s' : σ} (h : Run step inD s s') : ¬ inD s' := by
  induction h with | done hf => exact hf | step _ _ _ ih => exact ih

theorem congr {step' : σ → σ → Prop} (same : ∀ s, inD s → ∀ t, step s t ↔ step' s t)
    {s f : σ} (h : Run step inD s f) : Run step' inD s f := by
  induction h with | done hf => exact .done hf | step hin hs _ ih => exact .step hin ((same _ hin _).mp hs) ih

theorem det (hd : Det step inD) {s a b : σ} (ha : Run step inD s a) (hb : Run step inD s b) : a = b := by
  induction ha with
  | done hf => cases hb with | done _ => rfl | step hin _ _ => exact absurd hin hf
  | step hin hs _ ih => cases hb with | done hf => exact absurd hin hf | step _ hs' hr' => exact ih (hd _ _ _ hin hs' hs ▸ hr')

theorem exec (hd : Det step inD) {Q : σ → Prop} {s s' : σ} (h : Run step inD s s') (hq : Q s') :
    Exec step inD Q s := by
  unfold Exec; induction h with
  | done hf => exact .done ⟨hf, hq⟩
  | step hin hs _ ih => exact .step hin ⟨_, hs⟩ (fun u hu => hd _ _ _ hin hs hu ▸ ih hq)

theorem append {inner : σ → Prop} (sub : ∀ u, inner u → inD u) {s m f : σ}
    (h1 : Run step inner s m) (h2 : Run step inD m f) : Run step inD s f := by
  induction h1 with | done _ => exact h2 | step hin hs _ ih => exact .step (sub _ hin) hs (ih h2)

theorem N.split {inner : σ → Prop} (sub : ∀ u, inner u → inD u) {n : Nat} {s f : σ}
    (h : N step inD n s f) : ∃ m k, Run step inner s m ∧ N step inD k m f ∧ k ≤ n ∧ (inner s → k < n) := by
  induction h with
  | @done s hf => exact ⟨s, 0, .done (fun hi => hf (sub _ hi)), .done hf, Nat.le_refl _, fun hi => absurd (sub _ hi) hf⟩
  | @step n s s₁ f hin hs hr ih =>
    by_cases hi : inner s
    · obtain ⟨m, k, h1, h2, hk, _⟩ := ih; exact ⟨m, k, .step hi hs h1, h2, by omega, fun _ => by omega⟩
    · exact ⟨s, n + 1, .done hi, .step hin hs hr, Nat.le_refl _, fun h => absurd h hi⟩

theorem splitAtExit {whole segment : σ → Prop} (inside : ∀ s, segment s → whole s)
    {s t : σ} (run : Run step whole s t) : ∃ m, Run step segment s m ∧ Run step whole m t := by
  induction run with
  | done outside => exact ⟨_, .done (fun h => outside (inside _ h)), .done outside⟩
  | @step s u t hw next tail ih =>
    by_cases hs : segment s
    · obtain ⟨m, front, rest⟩ := ih; exact ⟨m, .step hs next front, rest⟩
    · exact ⟨s, .done hs, .step hw next tail⟩

private theorem single_aux {l l' : σ} : ∀ {s}, Run step (· = l) s l' → s = l → step l l' ∧ l' ≠ l := by
  intro s hs; induction hs with
  | done hn => intro e; exact absurd e hn
  | @step s s₁ _ _ hst rest ih =>
    intro e; subst e
    by_cases e1 : s₁ = s
    · exact ih e1
    · cases rest with | done hn => exact ⟨hst, hn⟩ | step hin' _ _ => exact absurd hin' e1

theorem single {l l' : σ} (h : Run step (· = l) l l') : step l l' ∧ l' ≠ l := single_aux h rfl

end Run

theorem Exec.run_exists {step step' : σ → σ → Prop} {inD : σ → Prop} {Q : σ → Prop}
    (mono : ∀ s s', step' s s' → step s s') {s : σ} (h : Exec step' inD Q s) :
    ∃ s', Run step inD s s' ∧ Q s' := by
  unfold Exec at h; induction h with
  | done hq => exact ⟨_, .done hq.1, hq.2⟩
  | step hd hex _ ih => obtain ⟨s₁, h₁⟩ := hex; obtain ⟨s', hr, hq⟩ := ih s₁ h₁; exact ⟨s', .step hd (mono _ _ h₁) hr, hq⟩

theorem Exec.run_all {step step' : σ → σ → Prop} {inD : σ → Prop} {Q : σ → Prop}
    (restrict : ∀ s s₁ s', step' s s₁ → step s s' → step' s s') {s : σ}
    (h : Exec step' inD Q s) : ∀ s', Run step inD s s' → Q s' := by
  unfold Exec at h; induction h with
  | done hq => intro s' hr; cases hr with | done _ => exact hq.2 | step hd _ _ => exact absurd hd hq.1
  | step hd hex _ ih =>
    intro s' hr; cases hr with
    | done hf => exact absurd hd hf
    | step _ hs hr' => obtain ⟨s₁, h₁⟩ := hex; exact ih _ (restrict _ _ _ h₁ hs) _ hr'

theorem Exec.run {step : σ → σ → Prop} {inD Q : σ → Prop} {s : σ} (h : Exec step inD Q s) :
    ∃ s', Run step inD s s' ∧ Q s' := Exec.run_exists (fun _ _ h => h) h

theorem TotalRefine.of_exec {stepL stepR : σ → σ → Prop} {inL inR : σ → Prop}
    {obs : σ → σ → Prop} {l0 r0 : σ} {QL QR : σ → Prop}
    (left : Exec stepL inL QL l0) (right : Exec stepR inR QR r0)
    (agree : ∀ l r, Run stepL inL l0 l → Run stepR inR r0 r → obs l r) :
    TotalRefine stepL stepR inL inR obs l0 r0 := by
  obtain ⟨l, run, _⟩ := left.run
  exact ⟨fun r hr => ⟨l, run, agree l r run hr⟩, fun _ => right.mono (fun _ _ => trivial)⟩

theorem TotalRefine.of_matched_runs {stepL stepR : σ → σ → Prop} {inL inR : σ → Prop}
    {obs : σ → σ → Prop} {l0 r0 l r : σ} (dl : Det stepL inL) (dr : Det stepR inR)
    (left : Run stepL inL l0 l) (right : Run stepR inR r0 r) (agree : obs l r) :
    TotalRefine stepL stepR inL inR obs l0 r0 :=
  TotalRefine.of_exec (left.exec dl (Q := fun _ => True) trivial)
    (right.exec dr (Q := fun _ => True) trivial)
    (fun _ _ hx hy => by rwa [Run.det dl hx left, Run.det dr hy right])

theorem CondTotalRefine.termPres {stepL stepR : σ → σ → Prop} {inL inR : σ → Prop}
    {obs : σ → σ → Prop} {l0 r0 : σ} (h : CondTotalRefine stepL stepR inL inR obs l0 r0) :
    TermPres stepL stepR inL inR l0 r0 := fun hl => (h hl).mono (fun _ _ => trivial)

theorem CondTotalRefine.of_runs {stepL stepR : σ → σ → Prop} {inL inR : σ → Prop}
    (hdR : Det stepR inR) {obs : σ → σ → Prop} {l0 r0 : σ}
    (h : ∀ l, Run stepL inL l0 l → ∃ r, Run stepR inR r0 r ∧ obs l r) :
    CondTotalRefine stepL stepR inL inR obs l0 r0 := fun hl => by
  obtain ⟨l, hl, _⟩ := hl.run; obtain ⟨r, hr, ho⟩ := h l hl; exact hr.exec hdR ⟨l, hl, ho⟩

theorem CondTotalRefine.totalRefine {stepL stepR : σ → σ → Prop} {inL inR : σ → Prop}
    {obs : σ → σ → Prop} {l0 r0 : σ} (h : CondTotalRefine stepL stepR inL inR obs l0 r0)
    (hl : Exec stepL inL (fun _ => True) l0) : TotalRefine stepL stepR inL inR obs l0 r0 :=
  ⟨fun r hr => Exec.run_all (step' := stepR) (fun _ _ _ _ h => h) (h hl) r hr, h.termPres⟩

theorem TotalRefine.condTotalRefine {stepL stepR : σ → σ → Prop} {inL inR : σ → Prop}
    {obs : σ → σ → Prop} {l0 r0 : σ} (h : TotalRefine stepL stepR inL inR obs l0 r0)
    (hdR : Det stepR inR) : CondTotalRefine stepL stepR inL inR obs l0 r0 := fun hl => by
  obtain ⟨r, hr, _⟩ := (h.2 hl).run; obtain ⟨l, hl', ho⟩ := h.1 r hr; exact hr.exec hdR ⟨l, hl', ho⟩

theorem totalRefine_iff_funEquiv {stepL stepR : σ → σ → Prop} {inL inR : σ → Prop}
    {enterL enterR : σ → σ} {pre : σ → Prop} {obs : σ → σ → σ → Prop}
    (hdL : Det stepL inL) (totL : ∀ s, pre s → Exec stepL inL (fun _ => True) (enterL s)) :
    (∀ s, pre s → TotalRefine stepL stepR inL inR (obs s) (enterL s) (enterR s)) ↔
      (PartialEquiv stepL inL stepR inR enterL enterR pre obs ∧
        ∀ s, pre s → Exec stepR inR (fun _ => True) (enterR s)) := by
  constructor
  · intro h; refine ⟨fun s sL sR hs hl hr => ?_, fun s hs => (h s hs).2 (totL s hs)⟩
    obtain ⟨l, hl', ho⟩ := (h s hs).1 sR hr; exact (Run.det hdL hl hl') ▸ ho
  · rintro ⟨pe, totR⟩ s hs; refine ⟨fun r hr => ?_, fun _ => totR s hs⟩
    obtain ⟨l, hl, _⟩ := (totL s hs).run; exact ⟨l, hl, pe s l r hs hl hr⟩

end Core

/-! ## Part 2: Asymmetric Segment Simulation (`RelSim`) -/

section RelSimSec
variable {σ : Type}

def RelComp (R S : σ → σ → Prop) (a c : σ) : Prop := ∃ b, R a b ∧ S b c

structure RelSim (stepL stepR : σ → σ → Prop) (inL inR : σ → Prop)
    (Inv : σ → σ → Prop) (obs : σ → σ → Prop) : Prop where
  dom : ∀ l r, Inv l r → (inL l ↔ inR r)
  final : ∀ l r, Inv l r → ¬ inL l → obs l r
  seg : ∀ l r, Inv l r → inL l →
    ∃ DL DR : σ → Prop, DL l ∧ (∀ u, DL u → inL u) ∧ (∀ u, DR u → inR u) ∧
      ∀ l', Run stepL DL l l' → ∃ r', Run stepR DR r r' ∧ Inv l' r'

namespace RelSim

theorem match_finished_run_N {stepL stepR : σ → σ → Prop} {inL inR : σ → Prop}
    {Inv obs : σ → σ → Prop} (h : RelSim stepL stepR inL inR Inv obs) :
    ∀ n l f, Run.N stepL inL n l f → ∀ r, Inv l r → ∃ g, Run stepR inR r g ∧ obs f g := by
  intro n; induction n using Nat.strongRecOn with
  | _ n ih =>
    intro l f run r inv
    by_cases hl : inL l
    · obtain ⟨DL, DR, hin, subL, subR, mt⟩ := h.seg l r inv hl
      obtain ⟨m, k, sL, rest, _, lt⟩ := run.split subL
      obtain ⟨r', sR, inv'⟩ := mt m sL
      obtain ⟨g, rg, ho⟩ := ih k (lt hin) m f rest r' inv'
      exact ⟨g, Run.append subR sR rg, ho⟩
    · rw [run.final hl]; exact ⟨r, .done (fun hr => hl ((h.dom l r inv).mpr hr)), h.final l r inv hl⟩

theorem match_finished_run {stepL stepR : σ → σ → Prop} {inL inR : σ → Prop}
    {Inv obs : σ → σ → Prop} (h : RelSim stepL stepR inL inR Inv obs)
    {l r f : σ} (inv : Inv l r) (run : Run stepL inL l f) : ∃ g, Run stepR inR r g ∧ obs f g :=
  let ⟨n, hn⟩ := run.toN; h.match_finished_run_N n l f hn r inv

theorem condTotalRefine {stepL stepR : σ → σ → Prop} {inL inR : σ → Prop}
    {Inv obs : σ → σ → Prop} (h : RelSim stepL stepR inL inR Inv obs) (hdR : Det stepR inR)
    {l r : σ} (inv : Inv l r) : CondTotalRefine stepL stepR inL inR obs l r :=
  CondTotalRefine.of_runs hdR (fun _ run => h.match_finished_run inv run)

theorem totalRefine {stepL stepR : σ → σ → Prop} {inL inR : σ → Prop}
    {Inv obs : σ → σ → Prop} (h : RelSim stepL stepR inL inR Inv obs) (hdR : Det stepR inR)
    {l r : σ} (inv : Inv l r) (totL : Exec stepL inL (fun _ => True) l) :
    TotalRefine stepL stepR inL inR obs l r := (h.condTotalRefine hdR inv).totalRefine totL

theorem ofShared {stepL stepR : σ → σ → Prop} {inL inR : σ → Prop}
    (dom : ∀ s, inL s ↔ inR s) (same : ∀ s, inL s → ∀ t, stepL s t ↔ stepR s t) :
    RelSim stepL stepR inL inR Eq Eq where
  dom := fun l _ e => e ▸ dom l
  final := fun _ _ e _ => e
  seg := fun l _ e hl => by
    subst e; refine ⟨(· = l), (· = l), rfl, fun u hu => hu ▸ hl, fun u hu => hu ▸ (dom l).mp hl, ?_⟩
    exact fun l' run => ⟨l', Run.congr (inD := (· = l)) (fun u (hu : u = l) t => same u (hu ▸ hl) t) run, rfl⟩

theorem refl (step : σ → σ → Prop) (inD : σ → Prop) : RelSim step step inD inD Eq Eq :=
  ofShared (fun _ => Iff.rfl) (fun _ _ _ => Iff.rfl)

def TransInv (in1 in3 : σ → Prop) (Inv12 Inv23 obs12 obs23 : σ → σ → Prop) (l r : σ) : Prop :=
  RelComp Inv12 Inv23 l r ∨ (¬ in1 l ∧ ¬ in3 r ∧ RelComp obs12 obs23 l r)

theorem TransInv.of_comp {in1 in3 : σ → Prop} {Inv12 Inv23 obs12 obs23 : σ → σ → Prop}
    {l r : σ} (h : RelComp Inv12 Inv23 l r) : TransInv in1 in3 Inv12 Inv23 obs12 obs23 l r := Or.inl h

theorem trans {step1 step2 step3 : σ → σ → Prop} {in1 in2 in3 : σ → Prop}
    {Inv12 Inv23 obs12 obs23 : σ → σ → Prop}
    (h12 : RelSim step1 step2 in1 in2 Inv12 obs12) (h23 : RelSim step2 step3 in2 in3 Inv23 obs23) :
    RelSim step1 step3 in1 in3 (TransInv in1 in3 Inv12 Inv23 obs12 obs23) (RelComp obs12 obs23) where
  dom := by
    rintro l r (⟨m, hm1, hm2⟩ | ⟨hn1, hn3, _⟩)
    · exact (h12.dom l m hm1).trans (h23.dom m r hm2)
    · exact ⟨fun h1 => absurd h1 hn1, fun h3 => absurd h3 hn3⟩
  final := by
    rintro l r (⟨m, hm1, hm2⟩ | ⟨_, _, hobs⟩) hn1
    · exact ⟨m, h12.final l m hm1 hn1, h23.final m r hm2 (fun h2 => hn1 ((h12.dom l m hm1).mpr h2))⟩
    · exact hobs
  seg := by
    rintro l r (⟨m, hm1, hm2⟩ | ⟨hn1, _, _⟩) h1
    · refine ⟨in1, in3, h1, fun _ hu => hu, fun _ hu => hu, fun l' run1 => ?_⟩
      obtain ⟨m', run2, o12⟩ := h12.match_finished_run hm1 run1
      obtain ⟨r', run3, o23⟩ := h23.match_finished_run hm2 run2
      exact ⟨r', run3, Or.inr ⟨run1.end_not_in, run3.end_not_in, m', o12, o23⟩⟩
    · exact absurd h1 hn1

end RelSim

/-! ## Part 3: Region Contracts & Compositional Refinement (`RegionContract`, `RegionRefines`) -/

structure RegionContract (σ : Type) where
  Rin : σ → σ → Prop
  Rout : σ → σ → σ → σ → Prop

def RegionRefines (stepL stepR : σ → σ → Prop) (inL inR : σ → Prop) (c : RegionContract σ) : Prop :=
  ∀ s t, c.Rin s t →
    PartialEquiv stepL inL stepR inR (fun _ => s) (fun _ => t) (fun _ => True) (fun _ => c.Rout s t) ∧
    TermPres stepL stepR inL inR s t

theorem RelSim.regionRefines {stepL stepR : σ → σ → Prop} {inL inR : σ → Prop} {c : RegionContract σ}
    (sim : ∀ s t, RelSim stepL stepR inL inR c.Rin (c.Rout s t)) (detR : Det stepR inR) :
    RegionRefines stepL stepR inL inR c := fun s t related =>
  ⟨fun _ l r _ left right => by
    obtain ⟨matched, run, observed⟩ := (sim s t).match_finished_run related left
    rwa [Run.det detR right run],
   (sim s t).condTotalRefine detR related |>.termPres⟩

theorem RegionRefines.matchRun {stepL stepR : σ → σ → Prop} {inL inR : σ → Prop}
    {c : RegionContract σ} (h : RegionRefines stepL stepR inL inR c) {s t : σ}
    (hin : c.Rin s t) (totL : Exec stepL inL (fun _ => True) s) :
    ∀ l, Run stepL inL s l → ∃ r, Run stepR inR t r ∧ c.Rout s t l r := fun l hl => by
  obtain ⟨part, term⟩ := h s t hin; obtain ⟨r, hr, _⟩ := (term totL).run
  exact ⟨r, hr, part s l r trivial hl hr⟩

theorem RegionRefines.totalRefineFunction {stepL stepR : σ → σ → Prop}
    {wholeL wholeR prefixL prefixR regionL regionR : σ → Prop}
    {contract : RegionContract σ} {obs : σ → σ → Prop} {s t : σ}
    (region : RegionRefines stepL stepR regionL regionR contract)
    (prefixInL : ∀ u, prefixL u → wholeL u) (prefixInR : ∀ u, prefixR u → wholeR u)
    (regionInL : ∀ u, regionL u → wholeL u) (regionInR : ∀ u, regionR u → wholeR u)
    (detL : Det stepL wholeL) (detR : Det stepR wholeR)
    (original : Exec stepL wholeL (fun _ => True) s)
    (matchPrefix : ∀ a, Run stepL prefixL s a → ∃ b, Run stepR prefixR t b ∧ contract.Rin a b)
    (continuation : ∀ a b l r f, Run stepL prefixL s a → Run stepR prefixR t b →
      contract.Rout a b l r → Run stepL wholeL l f → ∃ g, Run stepR wholeR r g ∧ obs f g) :
    TotalRefine stepL stepR wholeL wholeR obs s t := by
  obtain ⟨f, left, _⟩ := original.run
  obtain ⟨a, frontL, tailL⟩ := left.splitAtExit prefixInL
  obtain ⟨l, regionRunL, restL⟩ := tailL.splitAtExit regionInL
  obtain ⟨b, frontR, entry⟩ := matchPrefix a frontL
  obtain ⟨r, regionRunR, exit⟩ := region.matchRun entry
    (regionRunL.exec (fun u x y hu => detL u x y (regionInL u hu)) trivial) l regionRunL
  obtain ⟨g, restR, observed⟩ := continuation a b l r f frontL frontR exit restL
  exact TotalRefine.of_matched_runs detL detR left
    (frontR.append prefixInR (regionRunR.append regionInR restR)) observed

theorem PartialEquiv.of_prefix_region_continuation {stepL stepR : σ → σ → Prop}
    {wholeL wholeR prefixL prefixR regionL regionR : σ → Prop}
    {startL startR enterL enterR : σ → σ} {pre regionPre : σ → Prop} {obs regionObs : σ → σ → σ → Prop}
    (prefixInL : ∀ s, prefixL s → wholeL s) (prefixInR : ∀ s, prefixR s → wholeR s)
    (regionInL : ∀ s, regionL s → wholeL s) (regionInR : ∀ s, regionR s → wholeR s)
    (region : PartialEquiv stepL regionL stepR regionR enterL enterR regionPre regionObs)
    (entry : ∀ s l r, pre s → Run stepL prefixL (startL s) l → Run stepR prefixR (startR s) r →
      ∃ a, regionPre a ∧ enterL a = l ∧ enterR a = r)
    (continuation : ∀ s a l r f g, pre s → Run stepL prefixL (startL s) (enterL a) →
      Run stepR prefixR (startR s) (enterR a) → regionObs a l r →
      Run stepL wholeL l f → Run stepR wholeR r g → obs s f g) :
    PartialEquiv stepL wholeL stepR wholeR startL startR pre obs := by
  intro s f g hs left right
  obtain ⟨l, prefixLeft, tailLeft⟩ := left.splitAtExit prefixInL
  obtain ⟨r, prefixRight, tailRight⟩ := right.splitAtExit prefixInR
  obtain ⟨a, ha, hl, hr⟩ := entry s l r hs prefixLeft prefixRight
  obtain ⟨u, regionLeft, restLeft⟩ := tailLeft.splitAtExit regionInL
  obtain ⟨v, regionRight, restRight⟩ := tailRight.splitAtExit regionInR
  rw [← hl] at prefixLeft regionLeft; rw [← hr] at prefixRight regionRight
  exact continuation s a u v f g hs prefixLeft prefixRight (region a u v ha regionLeft regionRight) restLeft restRight

theorem regionRefines_of_func {stepL stepR : σ → σ → Prop} {inL inR : σ → Prop}
    {c : RegionContract σ} {evalL evalR : σ → σ} (detL : Det stepL inL) (detR : Det stepR inR)
    (runL_ok : ∀ s t, c.Rin s t → Run stepL inL s (evalL s))
    (runR_ok : ∀ s t, c.Rin s t → Run stepR inR t (evalR t))
    (post : ∀ s t, c.Rin s t → c.Rout s t (evalL s) (evalR t)) :
    RegionRefines stepL stepR inL inR c := fun s t hin =>
  ⟨fun _ l r _ hl hr => by rw [Run.det detL hl (runL_ok s t hin), Run.det detR hr (runR_ok s t hin)]; exact post s t hin,
   fun _ => (runR_ok s t hin).exec detR trivial⟩

end RelSimSec

/-! ## Part 4: Paired & Asymmetric `1 : k` Unrolled Loop Combinators -/

section PairedLoops
variable {σ : Type}

def ReachIter (step : σ → σ → Prop) (inD : σ → Prop) : Nat → σ → σ → Prop
  | 0, s, t => s = t
  | k + 1, s, t => ∃ m, Reach step inD (· = m) s ∧ ReachIter step inD k m t

theorem ReachIter.toReach {step : σ → σ → Prop} {inD : σ → Prop} :
    ∀ {k s t}, ReachIter step inD k s t → Reach step inD (· = t) s
  | 0, _, _, h => .done h
  | _ + 1, _, _, ⟨_, h1, h2⟩ => h1.trans (fun _ e => e.symm ▸ h2.toReach)

theorem ReachIter.trans {step : σ → σ → Prop} {inD : σ → Prop} :
    ∀ {k1 k2 s m t}, ReachIter step inD k1 s m → ReachIter step inD k2 m t → ReachIter step inD (k1 + k2) s t
  | 0, _, _, _, _, rfl, h2 => by simpa using h2
  | k1 + 1, k2, s, m, t, ⟨u, hu, hrest⟩, h2 => by rw [Nat.succ_add]; exact ⟨u, hu, hrest.trans h2⟩

theorem pairedLoop {left right : σ → σ → Prop} {inLeft inRight : σ → Prop}
    (inv : Nat → σ → σ → Prop)
    (iteration : ∀ n l r, inv (n + 1) l r →
      ∃ l' r', Reach left inLeft (· = l') l ∧ Reach right inRight (· = r') r ∧ inv n l' r') :
    ∀ n l r, inv n l r → ∃ l' r', Reach left inLeft (· = l') l ∧ Reach right inRight (· = r') r ∧ inv 0 l' r'
  | 0, l, r, h => ⟨l, r, .done rfl, .done rfl, h⟩
  | n + 1, l, r, h => by
    obtain ⟨lm, rm, hl, hr, hm⟩ := iteration n l r h
    obtain ⟨lf, rf, hlf, hrf, hf⟩ := pairedLoop inv iteration n lm rm hm
    exact ⟨lf, rf, hl.trans (fun _ e => e.symm ▸ hlf), hr.trans (fun _ e => e.symm ▸ hrf), hf⟩

theorem pairedLoop_unroll {left right : σ → σ → Prop} {inLeft inRight : σ → Prop}
    (k : Nat) (inv : Nat → σ → σ → Prop)
    (unrollStep : ∀ n l r, inv (n + k) l r →
      ∃ l' r', ReachIter left inLeft k l l' ∧ Reach right inRight (· = r') r ∧ inv n l' r') :
    ∀ q l r, inv (q * k) l r →
      ∃ l' r', ReachIter left inLeft (q * k) l l' ∧ ReachIter right inRight q r r' ∧
        Reach left inLeft (· = l') l ∧ Reach right inRight (· = r') r ∧ inv 0 l' r'
  | 0, l, r, h => by simp only [Nat.zero_mul] at h ⊢; exact ⟨l, r, rfl, rfl, .done rfl, .done rfl, h⟩
  | q + 1, l, r, h => by
    rw [Nat.succ_mul] at h
    obtain ⟨lm, rm, hlk, hr1, hm⟩ := unrollStep (q * k) l r h
    obtain ⟨lf, rf, hli, hri, _, _, hf⟩ := pairedLoop_unroll k inv unrollStep q lm rm hm
    have hliFull : ReachIter left inLeft ((q + 1) * k) l lf := by
      rw [show (q + 1) * k = k + q * k by rw [Nat.succ_mul, Nat.add_comm]]; exact hlk.trans hli
    have hriFull : ReachIter right inRight (q + 1) r rf := by
      rw [Nat.add_comm]; exact ReachIter.trans (⟨rm, hr1, rfl⟩ : ReachIter right inRight 1 r rm) hri
    exact ⟨lf, rf, hliFull, hriFull, hliFull.toReach, hriFull.toReach, hf⟩

theorem pairedLoop_unroll_with_tail {left right : σ → σ → Prop} {inLeft inRight : σ → Prop}
    (k : Nat) (hk : 0 < k) (inv : Nat → σ → σ → Prop)
    (unrollStep : ∀ n l r, inv (n + k) l r →
      ∃ l' r', ReachIter left inLeft k l l' ∧ Reach right inRight (· = r') r ∧ inv n l' r')
    (tailStep : ∀ n l r, n < k → inv (n + 1) l r →
      ∃ l' r', Reach left inLeft (· = l') l ∧ Reach right inRight (· = r') r ∧ inv n l' r') :
    ∀ n l r, inv n l r → ∃ l' r', Reach left inLeft (· = l') l ∧ Reach right inRight (· = r') r ∧ inv 0 l' r' := by
  intro n l r h
  let rem := n % k
  have hdiv : n = (n / k) * k + rem := by have := Nat.div_add_mod n k; rw [Nat.mul_comm] at this; exact this.symm
  have hremLt : rem < k := Nat.mod_lt n hk
  obtain ⟨am, bm, _, _, hl1, hr1, hm⟩ := pairedLoop_unroll k (fun m a b => inv (m + rem) a b)
    (fun m a b hab => by rw [show m + k + rem = (m + rem) + k by omega] at hab; exact unrollStep (m + rem) a b hab)
    (n / k) l r (hdiv ▸ h)
  simp only [Nat.zero_add] at hm
  obtain ⟨af, bf, hl2, hr2, hf⟩ := pairedLoop (fun m a b => m ≤ rem ∧ inv m a b)
    (fun m a b ⟨hle, hab⟩ => by obtain ⟨a', b', hla, hra, h'⟩ := tailStep m a b (by omega) hab; exact ⟨a', b', hla, hra, by omega, h'⟩)
    rem am bm ⟨Nat.le_refl _, hm⟩
  exact ⟨af, bf, hl1.trans (fun _ e => e.symm ▸ hl2), hr1.trans (fun _ e => e.symm ▸ hr2), hf.2⟩

end PairedLoops

/-! ## Part 5: Disjoint-Write Memory Rebasing (`MapFrame`, `rebaseMem`, `SweepDisjoint`) -/

section MapFrameSec

namespace MapFrame
def InZone {A B : Type} (frame : MapFrame A B) (Z : A → Prop) : Prop := ∀ p ∈ frame.writes, Z p.1
theorem inZone_nil {A B : Type} (Z : A → Prop) : (MapFrame.empty : MapFrame A B).InZone Z := fun _ h => by cases h
theorem inZone_append {A B : Type} {f1 f2 : MapFrame A B} {Z : A → Prop}
    (h1 : f1.InZone Z) (h2 : f2.InZone Z) : (f1.append f2).InZone Z := fun p hp =>
  (List.mem_append.mp hp).elim (h1 p) (h2 p)
end MapFrame

theorem rebaseMem_append {A B : Type} [DecidableEq A] (f1 f2 : MapFrame A B) (base : A → B) :
    rebaseMem (f1.append f2) base = rebaseMem f2 (rebaseMem f1 base) := by
  simp only [rebaseMem, MapFrame.append, List.foldl_append]

private theorem foldl_writeMem_not_in {A B : Type} [DecidableEq A] {Z : A → Prop} :
    ∀ (ws : List (A × B)) (m : A → B) (x : A), (∀ p ∈ ws, Z p.1) → ¬ Z x →
      ws.foldl (fun acc kv => writeMem acc kv.1 kv.2) m x = m x
  | [], _, _, _, _ => rfl
  | (a, v) :: rest, m, x, hZ, hnx => by
    simp only [List.foldl_cons]
    rw [foldl_writeMem_not_in rest _ x (fun p hp => hZ p (.tail _ hp)) hnx]
    simp [writeMem, show x ≠ a from fun h => hnx (h ▸ hZ (a, v) (.head _))]

theorem rebaseMem_disjoint_reads {A B : Type} [DecidableEq A] {frame : MapFrame A B} {R Z : A → Prop}
    (hzone : frame.InZone Z) (hdisj : ∀ x, R x → ¬ Z x) (base : A → B) :
    ∀ x, R x → rebaseMem frame base x = base x :=
  fun x hx => foldl_writeMem_not_in frame.writes base x hzone (hdisj x hx)

private theorem foldl_writeMem_congr_point {A B : Type} [DecidableEq A] :
    ∀ (ws : List (A × B)) (m1 m2 : A → B) (x : A), m1 x = m2 x →
      ws.foldl (fun acc kv => writeMem acc kv.1 kv.2) m1 x =
        ws.foldl (fun acc kv => writeMem acc kv.1 kv.2) m2 x
  | [], _, _, _, h => h
  | (_, _) :: rest, _, _, _, h => by
    simp only [List.foldl_cons]; apply foldl_writeMem_congr_point rest; unfold writeMem; split <;> first | rfl | exact h

theorem rebaseMem_congr_point {A B : Type} [DecidableEq A]
    (frame : MapFrame A B) (base1 base2 : A → B) (x : A) (h : base1 x = base2 x) :
    rebaseMem frame base1 x = rebaseMem frame base2 x :=
  foldl_writeMem_congr_point frame.writes base1 base2 x h

theorem rebaseMem_commutes_disjoint {A B : Type} [DecidableEq A] {f1 f2 : MapFrame A B} {Z1 Z2 : A → Prop}
    (h1 : f1.InZone Z1) (h2 : f2.InZone Z2) (hdisj : ∀ x, Z1 x → ¬ Z2 x) (base : A → B) :
    rebaseMem f2 (rebaseMem f1 base) = rebaseMem f1 (rebaseMem f2 base) := by
  have hside : ∀ (fa fb : MapFrame A B) (Zb : A → Prop) (x : A), fb.InZone Zb → ¬ Zb x →
      rebaseMem fb (rebaseMem fa base) x = rebaseMem fa (rebaseMem fb base) x := fun fa fb Zb x hb hnb => by
    change fb.writes.foldl (fun acc kv => writeMem acc kv.1 kv.2) (rebaseMem fa base) x = _
    rw [foldl_writeMem_not_in _ _ _ hb hnb]
    exact (rebaseMem_congr_point fa (rebaseMem fb base) base x (foldl_writeMem_not_in _ _ _ hb hnb)).symm
  funext x; by_cases hx1 : Z1 x
  · exact hside f1 f2 Z2 x h2 (hdisj x hx1)
  · exact (hside f2 f1 Z1 x h1 hx1).symm

def spanZone (s : SpanItem) (p : Nat × Nat) : Prop := p.1 = s.alloc ∧ s.lo ≤ p.2 ∧ p.2 < s.hi

theorem sweepDisjoint_rebaseMem_comm {B : Type} {xs : List SpanItem} (hsweep : allDisjointSweep xs = true)
    {s1 s2 : SpanItem} (h1 : s1 ∈ xs) (h2 : s2 ∈ xs) (hne : s1.owner ≠ s2.owner)
    (hw : s1.isWrite = true ∨ s2.isWrite = true) {f1 f2 : MapFrame (Nat × Nat) B}
    (hf1 : f1.InZone (spanZone s1)) (hf2 : f2.InZone (spanZone s2)) (base : (Nat × Nat) → B) :
    rebaseMem f2 (rebaseMem f1 base) = rebaseMem f1 (rebaseMem f2 base) :=
  rebaseMem_commutes_disjoint hf1 hf2 (fun _ ⟨h1a, h1lo, h1hi⟩ ⟨h2a, h2lo, h2hi⟩ => by
    have := allDisjointSweep_sound hsweep s1 h1 s2 h2 (h1a.symm.trans h2a) hne hw; omega) base

end MapFrameSec

/-! ## Part 6: Finite Iteration-Order Permutation (`IterBijection`) -/

section ReorderSec

def Writes {A B κ : Type} (eff : κ → (A → B) → (A → B)) (cells : κ → A → Prop) (Z : A → Prop) : Prop :=
  ∀ k m x, ¬ cells k x → ¬ Z x → eff k m x = m x

def Reads {A B κ : Type} (eff : κ → (A → B) → (A → B)) (cells : κ → A → Prop) (Out Z : A → Prop) : Prop :=
  ∀ k m m', (∀ x, ¬ Out x → ¬ Z x → m x = m' x) → ∀ x, cells k x → eff k m x = eff k m' x

def DisjointCells {A κ : Type} (cells : κ → A → Prop) : Prop :=
  ∀ k k', k ≠ k' → ∀ x, cells k x → ¬ cells k' x

theorem runUnits_other {A B κ : Type} {eff : κ → (A → B) → (A → B)} {cells : κ → A → Prop} {Z : A → Prop}
    (hw : Writes eff cells Z) : ∀ (ks : List κ) (m : A → B) (x : A), (∀ k ∈ ks, ¬ cells k x) → ¬ Z x →
      runUnits eff m ks x = m x
  | [], _, _, _, _ => rfl
  | k :: ks, m, x, hx, hz => by
    simp only [runUnits, List.foldl_cons]
    rw [show ks.foldl (fun acc k => eff k acc) (eff k m) = runUnits eff (eff k m) ks from rfl,
      runUnits_other hw ks (eff k m) x (fun k' hk' => hx k' (.tail _ hk')) hz]
    exact hw k m x (hx k (.head _)) hz

theorem runUnits_cell {A B κ : Type} {eff : κ → (A → B) → (A → B)} {cells : κ → A → Prop} {Out Z : A → Prop}
    (hw : Writes eff cells Z) (hr : Reads eff cells Out Z) (hd : DisjointCells cells)
    (hout : ∀ k x, cells k x → Out x) (hzc : ∀ k x, cells k x → ¬ Z x) :
    ∀ (ks : List κ) (m : A → B), ks.Nodup → ∀ k ∈ ks, ∀ x, cells k x → runUnits eff m ks x = eff k m x
  | [], _, _, _, hk, _, _ => absurd hk List.not_mem_nil
  | k₀ :: ks, m, hnd, k, hk, x, hx => by
    obtain ⟨hk₀, hnd⟩ := List.nodup_cons.mp hnd
    show runUnits eff (eff k₀ m) ks x = eff k m x
    rcases List.mem_cons.mp hk with rfl | hk
    · exact runUnits_other hw ks _ x (fun k' hk' => hd k k' (fun h => hk₀ (h ▸ hk')) x hx) (hzc k x hx)
    · rw [runUnits_cell hw hr hd hout hzc ks (eff k₀ m) hnd k hk x hx]
      exact hr k (eff k₀ m) m (fun y hy hz => by
        by_cases hc : cells k₀ y
        · exact absurd (hout k₀ y hc) hy
        · exact hw k₀ m y hc hz) x hx

theorem runUnits_agree {A B κ μ : Type} {effL : κ → (A → B) → (A → B)} {effR : μ → (A → B) → (A → B)}
    {cellsL : κ → A → Prop} {cellsR : μ → A → Prop} {Out Z : A → Prop}
    (hwL : Writes effL cellsL Z) (hrL : Reads effL cellsL Out Z) (hdL : DisjointCells cellsL)
    (hwR : Writes effR cellsR Z) (hrR : Reads effR cellsR Out Z) (hdR : DisjointCells cellsR)
    (houtL : ∀ k x, cellsL k x → Out x) (houtR : ∀ k x, cellsR k x → Out x)
    (hzL : ∀ k x, cellsL k x → ¬ Z x) (hzR : ∀ k x, cellsR k x → ¬ Z x)
    (ksL : List κ) (ksR : List μ) (hndL : ksL.Nodup) (hndR : ksR.Nodup)
    (hcovL : ∀ x, Out x → ∃ k ∈ ksL, cellsL k x) (hcovR : ∀ x, Out x → ∃ k ∈ ksR, cellsR k x)
    (m : A → B) (hcell : ∀ k ∈ ksL, ∀ j ∈ ksR, ∀ x, cellsL k x → cellsR j x → effL k m x = effR j m x) :
    ∀ x, ¬ Z x → runUnits effL m ksL x = runUnits effR m ksR x := fun x hz => by
  by_cases ho : Out x
  · obtain ⟨k, hk, hxk⟩ := hcovL x ho; obtain ⟨j, hj, hxj⟩ := hcovR x ho
    rw [runUnits_cell hwL hrL hdL houtL hzL ksL m hndL k hk x hxk,
      runUnits_cell hwR hrR hdR houtR hzR ksR m hndR j hj x hxj]
    exact hcell k hk j hj x hxk hxj
  · rw [runUnits_other hwL ksL m x (fun k _ h => ho (houtL k x h)) hz,
      runUnits_other hwR ksR m x (fun k _ h => ho (houtR k x h)) hz]

theorem cover_nat (l : List Nat) (n : Nat) (hnd : l.Nodup) (hlt : ∀ a ∈ l, a < n)
    (hlen : l.length = n) : ∀ m, m < n → m ∈ l := fun m hm =>
  Classical.byContradiction fun hn => by
    have hsub : l ⊆ (List.range n).erase m := fun a ha =>
      (List.mem_erase_of_ne (fun (e : a = m) => hn (e ▸ ha))).mpr (List.mem_range.mpr (hlt a ha))
    have hle := List.Nodup.length_le_of_subset hnd hsub
    rw [List.length_erase_of_mem (List.mem_range.mpr hm), List.length_range] at hle; omega

namespace IterBijection

theorem rank_injective {count : Nat} (π : IterBijection count) {i j : Fin count}
    (h : π.rank i = π.rank j) : i = j := by have := congrArg π.inv h; simpa [π.left_inv] using this

def ofRankInjective {count : Nat} (rank : Fin count → Fin count)
    (hinj : ∀ i j, rank i = rank j → i = j) : IterBijection count :=
  let findInv (j : Fin count) : { i : Fin count // rank i = j } :=
    have hndNat : ((List.finRange count).map (fun i => (rank i).val)).Nodup :=
      List.pairwise_map.mpr ((List.nodup_finRange count).imp fun hne heq => hne (hinj _ _ (Fin.ext heq)))
    have hmemNat : j.val ∈ (List.finRange count).map (fun i => (rank i).val) :=
      cover_nat _ count hndNat (fun _ ha => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha; exact (rank i).isLt) (by simp) j.val j.isLt
    match hfind : (List.finRange count).find? (fun i => decide (rank i = j)) with
    | some i => ⟨i, by have hsat := List.find?_some hfind; exact of_decide_eq_true hsat⟩
    | none => False.elim (by
        obtain ⟨i, hi, heq⟩ := List.mem_map.mp hmemNat
        have := List.find?_eq_none.mp hfind i hi; simp [Fin.ext heq] at this)
  { rank, inv := fun j => (findInv j).val,
    left_inv := fun i => hinj _ i (findInv (rank i)).property,
    right_inv := fun j => (findInv j).property }

end IterBijection

private theorem finRange_map_nodup {n : Nat} (π : IterBijection n) : ((List.finRange n).map π.rank).Nodup :=
  List.pairwise_map.mpr ((List.nodup_finRange n).imp fun hne heq => hne (π.rank_injective heq))

private theorem finRange_map_mem_iff {n : Nat} (π : IterBijection n) (k : Fin n) :
    k ∈ List.finRange n ↔ k ∈ (List.finRange n).map π.rank :=
  ⟨fun _ => List.mem_map.mpr ⟨π.inv k, List.mem_finRange _, π.right_inv k⟩, fun _ => List.mem_finRange k⟩

private theorem foldl_comm_perm_equiv {κ M : Type} (f : κ → M → M)
    (hcomm : ∀ a b, a ≠ b → ∀ m, f b (f a m) = f a (f b m)) {xs ys : List κ} (hp : xs.Perm ys) :
    xs.Nodup → ∀ m, xs.foldl (fun acc k => f k acc) m = ys.foldl (fun acc k => f k acc) m := by
  induction hp with
  | nil => intro _ _; rfl
  | cons _ _ ih => intro hnd m; exact ih (List.nodup_cons.mp hnd).2 (f _ m)
  | swap x y _ =>
    intro hnd m; simp only [List.foldl_cons, hcomm x y (fun h => (List.nodup_cons.mp hnd).1 (h ▸ .head _))]
  | trans hp1 _ ih1 ih2 => intro hnd m; exact (ih1 hnd m).trans (ih2 (hp1.nodup_iff.mp hnd) m)

theorem foldl_comm_nodup_equiv {κ M : Type} (f : κ → M → M)
    (hcomm : ∀ a b, a ≠ b → ∀ m, f b (f a m) = f a (f b m))
    (xs ys : List κ) (hndX : xs.Nodup) (hndY : ys.Nodup) (hmem : ∀ k, k ∈ xs ↔ k ∈ ys) (m : M) :
    xs.foldl (fun acc k => f k acc) m = ys.foldl (fun acc k => f k acc) m :=
  foldl_comm_perm_equiv f hcomm ((List.perm_ext_iff_of_nodup hndX hndY).mpr hmem) hndX m

theorem iterBijection_map_equiv {A B : Type} {n : Nat} {eff : Fin n → (A → B) → (A → B)}
    {cells : Fin n → A → Prop} {Out Z : A → Prop}
    (hw : Writes eff cells Z) (hr : Reads eff cells Out Z) (hd : DisjointCells cells)
    (hout : ∀ i x, cells i x → Out x) (hzc : ∀ i x, cells i x → ¬ Z x)
    (π : IterBijection n) (m : A → B) : ∀ x, ¬ Z x → runFin eff m x = runFin (fun i => eff (π.rank i)) m x := by
  intro x hz
  rw [show runFin (fun i => eff (π.rank i)) m = runUnits eff m ((List.finRange n).map π.rank) by simp only [runFin, runUnits, List.foldl_map]]
  by_cases hc : ∃ k : Fin n, cells k x
  · obtain ⟨k, hk⟩ := hc
    exact (runUnits_cell hw hr hd hout hzc _ m (List.nodup_finRange n) k (List.mem_finRange k) x hk).trans
      (runUnits_cell hw hr hd hout hzc _ m (finRange_map_nodup π) k ((finRange_map_mem_iff π k).mp (List.mem_finRange k)) x hk).symm
  · have hno : ∀ k : Fin n, ¬ cells k x := fun k hk => hc ⟨k, hk⟩
    exact (runUnits_other hw _ m x (fun k _ => hno k) hz).trans (runUnits_other hw _ m x (fun k _ => hno k) hz).symm

theorem iterBijection_mapFrame_equiv {A B : Type} [DecidableEq A] {n : Nat}
    (frames : Fin n → MapFrame A B) (cells : Fin n → A → Prop)
    (hin : ∀ i, (frames i).InZone (cells i)) (hd : DisjointCells cells)
    (π : IterBijection n) (m : A → B) :
    runFin (fun i mem => rebaseMem (frames i) mem) m = runFin (fun i mem => rebaseMem (frames (π.rank i)) mem) m := by
  rw [show runFin (fun i mem => rebaseMem (frames (π.rank i)) mem) m = ((List.finRange n).map π.rank).foldl (fun acc i => rebaseMem (frames i) acc) m by simp only [runFin, List.foldl_map]]
  exact foldl_comm_nodup_equiv (fun i mem => rebaseMem (frames i) mem)
    (fun i j hne mem => rebaseMem_commutes_disjoint (hin i) (hin j) (hd i j hne) mem)
    (List.finRange n) ((List.finRange n).map π.rank) (List.nodup_finRange n) (finRange_map_nodup π) (finRange_map_mem_iff π) m

theorem iterBijection_reduce_equiv {α : Type} {n : Nat} {ops : SemiringOps α} (law : SemiringLaw ops)
    (hcomm : ∀ a b, ops.add a b = ops.add b a) (term : Fin n → α) (π : IterBijection n) (init : α) :
    reduceFin ops term init = reduceFin ops (fun i => term (π.rank i)) init ∧
    runAffineLoop ops ((List.finRange n).map fun i => (ops.one, term i)) init =
      runAffineLoop ops ((List.finRange n).map fun i => (ops.one, term (π.rank i))) init := by
  have hred : reduceFin ops term init = reduceFin ops (fun i => term (π.rank i)) init := by
    rw [show reduceFin ops (fun i => term (π.rank i)) init = ((List.finRange n).map π.rank).foldl (fun acc i => ops.add acc (term i)) init by simp only [reduceFin, List.foldl_map]]
    exact foldl_comm_nodup_equiv (fun i acc => ops.add acc (term i))
      (fun a b _ acc => by rw [law.add_assoc, hcomm (term a) (term b), ← law.add_assoc])
      (List.finRange n) ((List.finRange n).map π.rank) (List.nodup_finRange n) (finRange_map_nodup π) (finRange_map_mem_iff π) init
  have hAff : ∀ (f : Fin n → α), runAffineLoop ops ((List.finRange n).map fun i => (ops.one, f i)) init = reduceFin ops f init := fun f => by
    unfold runAffineLoop reduceFin; rw [List.foldl_map]
    congr 1; funext x i; rw [law.one_mul]
  exact ⟨hred, by rw [hAff, hAff, hred]⟩

theorem ratSemiring_add_comm (a b : Rat) : ratSemiringOps.add a b = ratSemiringOps.add b a := Rat.add_comm a b
theorem bvSemiring_add_comm (w : Nat) (a b : BitVec w) : (bvSemiringOps w).add a b = (bvSemiringOps w).add b a := BitVec.add_comm a b
theorem intSemiring_add_comm (a b : Int) : intSemiringOps.add a b = intSemiringOps.add b a := Int.add_comm a b
theorem tropMaxSemiring_add_comm (a b : Option Int) : tropMaxSemiringOps.add a b = tropMaxSemiringOps.add b a := by
  cases a <;> cases b <;> simp [tropMaxSemiringOps] <;> omega

end ReorderSec

/-! ## Part 7: Direct `LoopSummary` → `RelSim` / `RegionRefines` Bridges -/

section LoopSummaryBridge

def affineLoopIn {α : Type} (s : AffineLoopState α) : Prop := s.pending ≠ []
def affineLoopStep {α : Type} (ops : SemiringOps α) (s s' : AffineLoopState α) : Prop :=
  ∃ st rest, s.pending = st :: rest ∧ s' = { pending := rest, acc := ops.add (ops.mul st.1 s.acc) st.2 }
def affineSummaryStep {α : Type} (ops : SemiringOps α) (s s' : AffineLoopState α) : Prop :=
  s.pending ≠ [] ∧ s' = { pending := [], acc := applySummary ops (summarizeSteps ops s.pending) s.acc }

theorem affineLoopStep_det {α : Type} (ops : SemiringOps α) : Det (affineLoopStep ops) affineLoopIn := by
  rintro s a b _ ⟨_, _, he1, rfl⟩ ⟨_, _, he2, rfl⟩; rw [he1] at he2; obtain ⟨rfl, rfl⟩ := List.cons.inj he2; rfl

theorem affineSummaryStep_det {α : Type} (ops : SemiringOps α) : Det (affineSummaryStep ops) affineLoopIn := by
  rintro _ _ _ _ ⟨_, rfl⟩ ⟨_, rfl⟩; rfl

theorem affineLoop_run {α : Type} (ops : SemiringOps α) :
    ∀ (steps : List (α × α)) (x : α), Run (affineLoopStep ops) affineLoopIn ⟨steps, x⟩ ⟨[], runAffineLoop ops steps x⟩
  | [], _ => .done (fun h => h rfl)
  | st :: rest, x => .step (by simp [affineLoopIn]) ⟨st, rest, rfl, rfl⟩ (affineLoop_run ops rest (ops.add (ops.mul st.1 x) st.2))

theorem affineSummary_run {α : Type} (ops : SemiringOps α) (law : SemiringLaw ops) (steps : List (α × α)) (x : α) :
    Run (affineSummaryStep ops) affineLoopIn ⟨steps, x⟩ ⟨[], applySummary ops (summarizeSteps ops steps) x⟩ := by
  cases steps with
  | nil => have hid : applySummary ops (summarizeSteps ops []) x = x := applySummary_id law x; rw [hid]; exact .done (fun h => h rfl)
  | cons _ _ => exact .step (by simp [affineLoopIn]) ⟨by simp, rfl⟩ (.done (fun h => h rfl))

theorem affineLoop_summary_relSim {α : Type} {ops : SemiringOps α} (law : SemiringLaw ops) :
    RelSim (affineLoopStep ops) (affineSummaryStep ops) affineLoopIn affineLoopIn
      Eq (fun l r => l.pending = [] ∧ r.pending = [] ∧ l.acc = r.acc) where
  dom := fun _ _ e => e ▸ Iff.rfl
  final := fun l _ e hl => by subst e; have hnil : l.pending = [] := Classical.byContradiction fun h => hl h; exact ⟨hnil, hnil, rfl⟩
  seg := fun l _ e hl => by
    subst e; refine ⟨affineLoopIn, affineLoopIn, hl, fun _ h => h, fun _ h => h, fun l' hrun => ?_⟩
    refine ⟨⟨[], applySummary ops (summarizeSteps ops l.pending) l.acc⟩, affineSummary_run ops law l.pending l.acc, ?_⟩
    rw [Run.det (affineLoopStep_det ops) hrun (affineLoop_run ops l.pending l.acc), runAffineLoop_eq_summary law]; rfl

theorem affineLoop_summary_regionRefines {α : Type} {ops : SemiringOps α} (law : SemiringLaw ops) :
    RegionRefines (affineLoopStep ops) (affineSummaryStep ops) affineLoopIn affineLoopIn
      { Rin := Eq, Rout := fun _ _ l r => l.pending = [] ∧ r.pending = [] ∧ l.acc = r.acc } :=
  RelSim.regionRefines (fun _ _ => affineLoop_summary_relSim law) (affineSummaryStep_det ops)

def tiledAffineIn {α : Type} : TiledAffineState α → Prop
  | .flat steps _ => steps ≠ [] | .tiled chunks _ => chunks ≠ []

def tiledAffineStepL {α : Type} (ops : SemiringOps α) : TiledAffineState α → TiledAffineState α → Prop
  | .flat (st :: rest) x, s' => s' = .flat rest (ops.add (ops.mul st.1 x) st.2) | _, _ => False

def tiledAffineStepR {α : Type} (ops : SemiringOps α) : TiledAffineState α → TiledAffineState α → Prop
  | .tiled (ch :: rest) x, s' => s' = .tiled rest (applySummary ops (summarizeSteps ops ch) x) | _, _ => False

theorem tiledAffineStepL_det {α : Type} (ops : SemiringOps α) : Det (tiledAffineStepL ops) tiledAffineIn := by
  rintro (⟨_ | _, _⟩ | ⟨_, _⟩) _ _ _ ha hb <;> first | exact ha.trans hb.symm | cases ha

theorem tiledAffineStepR_det {α : Type} (ops : SemiringOps α) : Det (tiledAffineStepR ops) tiledAffineIn := by
  rintro (⟨_, _⟩ | ⟨_ | _, _⟩) _ _ _ ha hb <;> first | exact ha.trans hb.symm | cases ha

theorem tiledAffine_runL {α : Type} (ops : SemiringOps α) :
    ∀ (steps : List (α × α)) (x : α), Run (tiledAffineStepL ops) tiledAffineIn (.flat steps x) (.flat [] (runAffineLoop ops steps x))
  | [], _ => .done (fun h => h rfl)
  | st :: rest, x => .step (by simp [tiledAffineIn]) rfl (tiledAffine_runL ops rest (ops.add (ops.mul st.1 x) st.2))

theorem tiledAffine_runR {α : Type} (ops : SemiringOps α) :
    ∀ (chunks : List (List (α × α))) (x : α), Run (tiledAffineStepR ops) tiledAffineIn (.tiled chunks x)
      (.tiled [] (chunks.foldl (fun acc ch => applySummary ops (summarizeSteps ops ch) acc) x))
  | [], _ => .done (fun h => h rfl)
  | ch :: rest, x => .step (by simp [tiledAffineIn]) rfl (tiledAffine_runR ops rest (applySummary ops (summarizeSteps ops ch) x))

private theorem foldl_applySummary_chunks {α : Type} {ops : SemiringOps α} (law : SemiringLaw ops) :
    ∀ (chunks : List (List (α × α))) (s : α × α) (init : α),
      chunks.foldl (fun acc ch => applySummary ops (summarizeSteps ops ch) acc) (applySummary ops s init) =
      applySummary ops (chunks.foldl (fun acc ch => composeStep ops (summarizeSteps ops ch) acc) s) init
  | [], _, _ => rfl
  | ch :: rest, s, init => by
    simp only [List.foldl_cons]; rw [← composeStep_apply law (summarizeSteps ops ch) s init]
    exact foldl_applySummary_chunks law rest (composeStep ops (summarizeSteps ops ch) s) init

theorem affineLoop_chunks_regionRefines {α : Type} {ops : SemiringOps α} (law : SemiringLaw ops) :
    RegionRefines (tiledAffineStepL ops) (tiledAffineStepR ops) tiledAffineIn tiledAffineIn
      { Rin := fun l r => ∃ chunks x, l = .flat chunks.flatten x ∧ r = .tiled chunks x
        Rout := fun _ _ l r => l.getAcc = r.getAcc } := by
  rintro _ _ ⟨chunks, x, rfl, rfl⟩
  refine ⟨fun _ l r _ hl hr => ?_, fun _ => (tiledAffine_runR ops chunks x).exec (tiledAffineStepR_det ops) trivial⟩
  rw [Run.det (tiledAffineStepL_det ops) hl (tiledAffine_runL ops chunks.flatten x),
    Run.det (tiledAffineStepR_det ops) hr (tiledAffine_runR ops chunks x)]
  dsimp only [TiledAffineState.getAcc]
  rw [runAffineLoop_eq_summary law chunks.flatten x]
  change applySummary ops (summarizeSteps ops chunks.flatten) x = _
  rw [summarizeSteps_chunks law chunks]
  have hfold := foldl_applySummary_chunks law chunks (ops.one, ops.zero) x
  rw [applySummary_id law x] at hfold; exact hfold.symm

def ppMachineIn {T Acc : Type} : PingPongMachineState T Acc → Prop
  | .seq done _ _ | .pp done _ _ => done = false

def ppSeqStep {T Acc : Type} (loadTile : Nat → T) (consume : Acc → T → Acc) :
    PingPongMachineState T Acc → PingPongMachineState T Acc → Prop
  | .seq false n acc, s' => s' = .seq true n (runSequential loadTile consume acc n) | _, _ => False

def ppPipeStep {T Acc : Type} (loadTile : Nat → T) (consume : Acc → T → Acc) :
    PingPongMachineState T Acc → PingPongMachineState T Acc → Prop
  | .pp false n st, s' => s' = .pp true n (runPingPong loadTile consume st.acc n) | _, _ => False

def ppPipeUnrolled2Step {T Acc : Type} (loadTile : Nat → T) (consume : Acc → T → Acc) :
    PingPongMachineState T Acc → PingPongMachineState T Acc → Prop
  | .pp false n st, s' => s' = .pp true n (runPingPongUnrolled2 loadTile consume st.acc n) | _, _ => False

theorem ppSeqStep_det {T Acc : Type} (loadTile : Nat → T) (consume : Acc → T → Acc) :
    Det (ppSeqStep loadTile consume) ppMachineIn := by
  rintro (⟨_ | _, _, _⟩ | ⟨_, _, _⟩) _ _ _ ha hb <;> first | exact ha.trans hb.symm | cases ha

theorem ppPipeStep_det {T Acc : Type} (loadTile : Nat → T) (consume : Acc → T → Acc) :
    Det (ppPipeStep loadTile consume) ppMachineIn := by
  rintro (⟨_, _, _⟩ | ⟨_ | _, _, _⟩) _ _ _ ha hb <;> first | exact ha.trans hb.symm | cases ha

theorem ppPipeUnrolled2Step_det {T Acc : Type} (loadTile : Nat → T) (consume : Acc → T → Acc) :
    Det (ppPipeUnrolled2Step loadTile consume) ppMachineIn := by
  rintro (⟨_, _, _⟩ | ⟨_ | _, _, _⟩) _ _ _ ha hb <;> first | exact ha.trans hb.symm | cases ha

theorem pingPong_relSim {T Acc : Type} (loadTile : Nat → T) (consume : Acc → T → Acc) :
    RelSim (ppSeqStep loadTile consume) (ppPipeStep loadTile consume) ppMachineIn ppMachineIn
      (fun l r => ∃ done n init st, l = .seq done n init ∧ r = .pp done n st ∧ st.acc = init)
      (fun l r => ppMachineAcc l = ppMachineAcc r) where
  dom := by rintro _ _ ⟨_, _, _, _, rfl, rfl, _⟩; exact Iff.rfl
  final := by rintro _ _ ⟨_, _, _, _, rfl, rfl, hacc⟩ _; exact hacc.symm
  seg := by
    rintro _ _ ⟨done, n, init, st, rfl, rfl, hacc⟩ hl
    have hfalse : done = false := hl; subst hfalse
    refine ⟨ppMachineIn, ppMachineIn, rfl, fun _ h => h, fun _ h => h, fun l' hrunL => ?_⟩
    have hle := Run.det (ppSeqStep_det loadTile consume) hrunL (.step rfl rfl (.done (by simp [ppMachineIn])))
    refine ⟨.pp true n (runPingPong loadTile consume st.acc n), .step rfl rfl (.done (by simp [ppMachineIn])),
      true, n, runSequential loadTile consume init n, runPingPong loadTile consume st.acc n, hle, rfl, ?_⟩
    rw [hacc]; exact pingPong_parity_equiv loadTile consume init n

theorem pingPong_regionRefines {T Acc : Type} (loadTile : Nat → T) (consume : Acc → T → Acc) :
    RegionRefines (ppSeqStep loadTile consume) (ppPipeStep loadTile consume) ppMachineIn ppMachineIn
      { Rin := fun l r => ∃ done n init st, l = .seq done n init ∧ r = .pp done n st ∧ st.acc = init
        Rout := fun _ _ l r => ppMachineAcc l = ppMachineAcc r } :=
  RelSim.regionRefines (fun _ _ => pingPong_relSim loadTile consume) (ppPipeStep_det loadTile consume)

theorem pingPongUnrolled2_regionRefines {T Acc : Type} (loadTile : Nat → T) (consume : Acc → T → Acc) :
    RegionRefines (ppSeqStep loadTile consume) (ppPipeUnrolled2Step loadTile consume) ppMachineIn ppMachineIn
      { Rin := fun l r => ∃ n init st, l = .seq false n init ∧ r = .pp false n st ∧ st.acc = init
        Rout := fun _ _ l r => ppMachineAcc l = ppMachineAcc r } :=
  regionRefines_of_func (ppSeqStep_det loadTile consume) (ppPipeUnrolled2Step_det loadTile consume)
    (evalL := fun s => match s with | .seq false n init => .seq true n (runSequential loadTile consume init n) | _ => s)
    (evalR := fun t => match t with | .pp false n st => .pp true n (runPingPongUnrolled2 loadTile consume st.acc n) | _ => t)
    (by rintro _ _ ⟨n, init, _, rfl, _, _⟩; exact .step rfl rfl (.done (by simp [ppMachineIn])))
    (by rintro _ _ ⟨n, _, st, _, rfl, _⟩; exact .step rfl rfl (.done (by simp [ppMachineIn])))
    (by rintro _ _ ⟨n, init, st, rfl, rfl, hacc⟩; dsimp only [ppMachineAcc]; rw [hacc, pingPongUnrolled2_parity_equiv])

end LoopSummaryBridge
end AIRLean.Prove.RelSim
