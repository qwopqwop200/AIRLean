/-! Barrier-epoch & loop-cut assume-guarantee region slicing (`RegionSlice`). -/

namespace AIRLean.Prove.RegionSlice

structure Region (S : Type) where
  name : String
  pre : S → Prop
  post : S → Prop
  frame : S → S → Prop
  step : S → S

def Region.Sound {S : Type} (r : Region S) : Prop :=
  ∀ s, r.pre s → r.post (r.step s) ∧ r.frame s (r.step s)

def runRegions {S : Type} : List (Region S) → S → S
  | [], s => s
  | r :: rs, s => runRegions rs (r.step s)

structure RegionPlan (S : Type) where
  regions : List (Region S)
  entryPre : S → Prop
  exitPost : S → Prop
  globalFrame : S → S → Prop

def ValidRegionChain {S : Type} (globalFrame : S → S → Prop) (curPre finalPost : S → Prop) : List (Region S) → Prop
  | [] => ∀ s, curPre s → finalPost s
  | r :: rs =>
    (∀ s, curPre s → r.pre s) ∧ r.Sound ∧ (∀ s1 s2, r.frame s1 s2 → globalFrame s1 s2) ∧
    ValidRegionChain globalFrame r.post finalPost rs

theorem regionChain_sound {S : Type} (plan : RegionPlan S)
    (hrefl : ∀ s, plan.globalFrame s s)
    (htrans : ∀ a b c, plan.globalFrame a b → plan.globalFrame b c → plan.globalFrame a c)
    (hchain : ValidRegionChain plan.globalFrame plan.entryPre plan.exitPost plan.regions)
    (s0 : S) (h0 : plan.entryPre s0) :
    plan.exitPost (runRegions plan.regions s0) ∧ plan.globalFrame s0 (runRegions plan.regions s0) := by
  have aux : ∀ (rs : List (Region S)) (curPre : S → Prop) (s : S),
      ValidRegionChain plan.globalFrame curPre plan.exitPost rs → curPre s →
      plan.exitPost (runRegions rs s) ∧ plan.globalFrame s (runRegions rs s) := fun rs => by
    induction rs with
    | nil => intro _ s hvc hs; exact ⟨hvc s hs, hrefl s⟩
    | cons r rest ih =>
      intro _ s ⟨hpre, hsound, hfr, hrest⟩ hs
      obtain ⟨hpost, hstepFr⟩ := hsound s (hpre s hs)
      obtain ⟨hfinPost, hfinFr⟩ := ih r.post (r.step s) hrest hpost
      exact ⟨hfinPost, htrans s (r.step s) _ (hfr s (r.step s) hstepFr) hfinFr⟩
  exact aux plan.regions plan.entryPre s0 hchain h0

inductive CutKind where | barrier (memFlags : Nat) | loopCut (loopHead : Nat) deriving Repr, BEq, DecidableEq, Inhabited

structure RegionSpec where
  name : String
  reqFacts : List Nat
  ensFacts : List Nat
  modSlots : List Nat
  cutAfter : Option CutKind := none
  deriving Repr, BEq, DecidableEq, Inhabited

structure RegionPlanSpec where
  entryFacts : List Nat
  goalFacts : List Nat
  protectedSlots : List Nat
  regions : List RegionSpec
  deriving Repr, BEq, DecidableEq, Inhabited

def factsCoverB (avail req : List Nat) : Bool := req.all (avail.contains ·)
def frameDisjointB (modSlots protectedSlots : List Nat) : Bool := protectedSlots.all (!modSlots.contains ·)

def checkRegionSpecsLoop (protectedSlots goalFacts : List Nat) : List Nat → List RegionSpec → Bool
  | curFacts, [] => factsCoverB curFacts goalFacts
  | curFacts, r :: rs =>
    factsCoverB curFacts r.reqFacts && frameDisjointB r.modSlots protectedSlots &&
    checkRegionSpecsLoop protectedSlots goalFacts r.ensFacts rs

def checkRegionPlanB (plan : RegionPlanSpec) : Bool :=
  checkRegionSpecsLoop plan.protectedSlots plan.goalFacts plan.entryFacts plan.regions

def ConcreteRegionSound {S : Type} (holds : Nat → S → Prop) (slotVal : Nat → S → Nat)
    (spec : RegionSpec) (step : S → S) : Prop :=
  ∀ s, (∀ f ∈ spec.reqFacts, holds f s) →
    (∀ f ∈ spec.ensFacts, holds f (step s)) ∧ (∀ slot, slot ∉ spec.modSlots → slotVal slot (step s) = slotVal slot s)

def runSteps {S : Type} : List (S → S) → S → S
  | [], s => s
  | f :: fs, s => runSteps fs (f s)

def buildRegions {S : Type} (holds : Nat → S → Prop) (slotVal : Nat → S → Nat) :
    List RegionSpec → List (S → S) → List (Region S)
  | [], _ | _, [] => []
  | r :: rs, f :: fs =>
    { name := r.name, pre := fun s => ∀ fid ∈ r.reqFacts, holds fid s, post := fun s => ∀ fid ∈ r.ensFacts, holds fid s
      frame := fun s1 s2 => ∀ slot, slot ∉ r.modSlots → slotVal slot s2 = slotVal slot s1, step := f } ::
    buildRegions holds slotVal rs fs

private theorem runRegions_buildRegions {S : Type} (holds : Nat → S → Prop) (slotVal : Nat → S → Nat) :
    ∀ (specs : List RegionSpec) (steps : List (S → S)) (s : S),
      specs.length = steps.length → runRegions (buildRegions holds slotVal specs steps) s = runSteps steps s
  | [], [], _, _ => rfl
  | _ :: rs, _ :: fs, _, hlen => runRegions_buildRegions holds slotVal rs fs _ (by simpa using hlen)
  | [], _ :: _, _, hlen | _ :: _, [], _, hlen => by simp at hlen

theorem checkRegionPlanB_sound {S : Type} (holds : Nat → S → Prop) (slotVal : Nat → S → Nat)
    (plan : RegionPlanSpec) (steps : List (S → S)) (hchk : checkRegionPlanB plan = true)
    (hlen : plan.regions.length = steps.length)
    (hlocal : ∀ i (hi : i < plan.regions.length) (hsi : i < steps.length), ConcreteRegionSound holds slotVal plan.regions[i] steps[i])
    (s0 : S) (hinit : ∀ f ∈ plan.entryFacts, holds f s0) :
    (∀ f ∈ plan.goalFacts, holds f (runSteps steps s0)) ∧
    (∀ slot ∈ plan.protectedSlots, slotVal slot (runSteps steps s0) = slotVal slot s0) := by
  let globalFrame : S → S → Prop := fun s1 s2 => ∀ slot ∈ plan.protectedSlots, slotVal slot s2 = slotVal slot s1
  have hvalid : ∀ (curFacts : List Nat) (rs : List RegionSpec) (fs : List (S → S)),
      checkRegionSpecsLoop plan.protectedSlots plan.goalFacts curFacts rs = true → rs.length = fs.length →
      (∀ i (hi : i < rs.length) (hsi : i < fs.length), ConcreteRegionSound holds slotVal rs[i] fs[i]) →
      ValidRegionChain globalFrame (fun s => ∀ f ∈ curFacts, holds f s) (fun s => ∀ f ∈ plan.goalFacts, holds f s)
        (buildRegions holds slotVal rs fs) := fun curFacts rs => by
    induction rs generalizing curFacts with
    | nil =>
      intro fs hloop hle _; cases fs with
      | nil => intro s hs f hf; exact hs f (List.contains_iff_mem.mp ((List.all_eq_true.mp hloop) f hf))
      | cons _ _ => simp at hle
    | cons r rest ih =>
      intro fs hloop hle hloc; cases fs with
      | nil => simp at hle
      | cons f frest =>
        simp only [checkRegionSpecsLoop, Bool.and_eq_true] at hloop
        obtain ⟨⟨hcov, hfr⟩, hrestLoop⟩ := hloop
        refine ⟨fun s hs fid hfid => hs fid (List.contains_iff_mem.mp ((List.all_eq_true.mp hcov) fid hfid)),
          hloc 0 (by simp) (by simp), fun s1 s2 hstepFr slot hslot => hstepFr slot fun hmem => ?_,
          ih r.ensFacts frest hrestLoop (by simpa using hle) fun i hi hsi => hloc (i + 1) (by simpa using hi) (by simpa using hsi)⟩
        have hb := (List.all_eq_true.mp hfr) slot hslot
        simp only [Bool.not_eq_true', List.contains_iff_mem.mpr hmem] at hb; cases hb
  have hres := regionChain_sound (RegionPlan.mk (buildRegions holds slotVal plan.regions steps)
      (fun s => ∀ f ∈ plan.entryFacts, holds f s) (fun s => ∀ f ∈ plan.goalFacts, holds f s) globalFrame)
    (fun _ _ _ => rfl) (fun _ _ _ hab hbc slot hslot => (hbc slot hslot).trans (hab slot hslot))
    (hvalid plan.entryFacts plan.regions steps hchk hlen hlocal) s0 hinit
  rwa [runRegions_buildRegions holds slotVal plan.regions steps s0 hlen] at hres

end AIRLean.Prove.RegionSlice
