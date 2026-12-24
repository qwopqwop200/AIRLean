/-!
# Barrier-Epoch & Loop-Cut Assume-Guarantee Region Slicing (`Prove/RegionSlice.lean`)

Splits a GPU kernel into sequential regions `[R_1, ..., R_m]` separated by certified barriers or
loop cuts, where each region `R_i` carries an explicit assume-guarantee contract `(pre, post, frame)`.
Proves compositional soundness (`regionChain_sound`): proving each region independently against its
local contract and verifying cut compatibility (`post_i → pre_{i+1}`) yields end-to-end safety and
frame preservation across the entire function without monolithic path explosion.

Also includes a concrete decidable `RegionPlanSpec` + `checkRegionPlanB` checker (with soundness
theorem `checkRegionPlanB_sound`) for certifying barrier-separated / loop-cut region plans in O(m).
-/

namespace AIRLean.Prove.RegionSlice

/-! ## Abstract Assume-Guarantee Region Slicing -/

/-- A single kernel region with local precondition `pre`, postcondition `post`, frame preservation
relation `frame : S → S → Prop` (e.g., untouched buffers/slots remain equal), and operational
transition `step : S → S`. -/
structure Region (S : Type) where
  name : String
  pre : S → Prop
  post : S → Prop
  frame : S → S → Prop
  step : S → S

/-- Local soundness of a single region: whenever `pre s` holds, `step s` satisfies `post` and
`frame s (step s)`. -/
def Region.Sound {S : Type} (r : Region S) : Prop :=
  ∀ s, r.pre s → r.post (r.step s) ∧ r.frame s (r.step s)

/-- Sequential execution of a region chain `[R_1, ..., R_m]` starting from state `s0`. -/
def runRegions {S : Type} : List (Region S) → S → S
  | [], s => s
  | r :: rs, s => runRegions rs (r.step s)

/-- A `RegionPlan S` splits a function into sequential regions `regions` separated by barrier/cut
boundaries, with an overall precondition `entryPre`, overall postcondition `exitPost`, and
reflexive-transitive global frame relation `globalFrame`. -/
structure RegionPlan (S : Type) where
  regions : List (Region S)
  entryPre : S → Prop
  exitPost : S → Prop
  globalFrame : S → S → Prop

/-- Inductive cut-compatibility predicate for a chain of regions starting from current assertion
`curPre` and ending at `finalPost`:
* empty chain: `curPre` entails `finalPost`;
* `r :: rs`: `curPre` entails `r.pre`, `r` is locally sound, `r.frame` refines `globalFrame`, and
  the remaining chain `rs` is valid starting from `r.post`. -/
def ValidRegionChain {S : Type} (globalFrame : S → S → Prop)
    (curPre : S → Prop) (finalPost : S → Prop) : List (Region S) → Prop
  | [] => ∀ s, curPre s → finalPost s
  | r :: rs =>
    (∀ s, curPre s → r.pre s) ∧
    r.Sound ∧
    (∀ s1 s2, r.frame s1 s2 → globalFrame s1 s2) ∧
    ValidRegionChain globalFrame r.post finalPost rs

/-- **Theorem `regionChain_sound`**: compositional assume-guarantee soundness for arbitrary
barrier-epoch and loop-cut region decompositions `[R_1, ..., R_m]`.
If `globalFrame` is reflexive and transitive, the initial state `s0` satisfies `plan.entryPre s0`,
and every region + cut satisfies `ValidRegionChain`, then executing the full chain
`runRegions plan.regions s0` satisfies `plan.exitPost` AND `plan.globalFrame s0 (runRegions ...)`. -/
theorem regionChain_sound {S : Type} (plan : RegionPlan S)
    (hrefl : ∀ s, plan.globalFrame s s)
    (htrans : ∀ a b c, plan.globalFrame a b → plan.globalFrame b c → plan.globalFrame a c)
    (hchain : ValidRegionChain plan.globalFrame plan.entryPre plan.exitPost plan.regions)
    (s0 : S) (h0 : plan.entryPre s0) :
    plan.exitPost (runRegions plan.regions s0) ∧
    plan.globalFrame s0 (runRegions plan.regions s0) := by
  have aux : ∀ (rs : List (Region S)) (curPre : S → Prop) (s : S),
      ValidRegionChain plan.globalFrame curPre plan.exitPost rs →
      curPre s →
      plan.exitPost (runRegions rs s) ∧ plan.globalFrame s (runRegions rs s) := by
    intro rs
    induction rs with
    | nil =>
      intro curPre s hvc hs
      exact ⟨hvc s hs, hrefl s⟩
    | cons r rest ih =>
      intro curPre s hvc hs
      obtain ⟨hpre, hsound, hfr, hrest⟩ := hvc
      obtain ⟨hpost, hstepFr⟩ := hsound s (hpre s hs)
      obtain ⟨hfinPost, hfinFr⟩ := ih r.post (r.step s) hrest hpost
      exact ⟨hfinPost, htrans s (r.step s) (runRegions rest (r.step s)) (hfr s (r.step s) hstepFr) hfinFr⟩
  exact aux plan.regions plan.entryPre s0 hchain h0

/-! ## Concrete Decidable Barrier-Epoch / Loop-Cut Region Plan Checker -/

/-- Separator boundary kind between adjacent regions. -/
inductive CutKind where
  | barrier (memFlags : Nat)
  | loopCut (loopHead : Nat)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Concrete symbolic contract for a single region over tagged state assertions (represented by
non-empty list of guaranteed fact IDs) and modified buffer slots (`modSlots`). -/
structure RegionSpec where
  name : String
  reqFacts : List Nat      -- precondition fact IDs required at region entry
  ensFacts : List Nat      -- postcondition fact IDs guaranteed at region exit
  modSlots : List Nat      -- buffer slots potentially modified by this region
  cutAfter : Option CutKind := none
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Concrete multi-region verification plan. -/
structure RegionPlanSpec where
  entryFacts : List Nat
  goalFacts : List Nat
  protectedSlots : List Nat -- global frame slots that no region may modify
  regions : List RegionSpec
  deriving Repr, BEq, DecidableEq, Inhabited

/-- True iff every fact ID in `req` is present in `avail`. -/
def factsCoverB (avail req : List Nat) : Bool :=
  req.all (fun f => avail.contains f)

/-- True iff `modSlots` modifies none of `protectedSlots`. -/
def frameDisjointB (modSlots protectedSlots : List Nat) : Bool :=
  protectedSlots.all (fun s => !modSlots.contains s)

/-- Check that every cut in `regions` chains assumptions (`reqFacts ⊆ prevFacts`), guarantees
`goalFacts` at the end, and respects `protectedSlots` frame isolation. -/
def checkRegionSpecsLoop (protectedSlots goalFacts : List Nat) :
    List Nat → List RegionSpec → Bool
  | curFacts, [] => factsCoverB curFacts goalFacts
  | curFacts, r :: rs =>
    factsCoverB curFacts r.reqFacts &&
    frameDisjointB r.modSlots protectedSlots &&
    checkRegionSpecsLoop protectedSlots goalFacts r.ensFacts rs

/-- Decidable O(m) checker for a `RegionPlanSpec`. -/
def checkRegionPlanB (plan : RegionPlanSpec) : Bool :=
  checkRegionSpecsLoop plan.protectedSlots plan.goalFacts plan.entryFacts plan.regions

/-- Semantic interpretation of a `RegionPlanSpec` over concrete states `S` with fact evaluator
`holds : Nat → S → Prop` and slot reader `slotVal : Nat → S → Nat`. -/
def ConcreteRegionSound {S : Type} (holds : Nat → S → Prop) (slotVal : Nat → S → Nat)
    (spec : RegionSpec) (step : S → S) : Prop :=
  ∀ s,
    (∀ f ∈ spec.reqFacts, holds f s) →
    (∀ f ∈ spec.ensFacts, holds f (step s)) ∧
    (∀ slot, slot ∉ spec.modSlots → slotVal slot (step s) = slotVal slot s)

/-- Execute a list of concrete step functions sequentially. -/
def runSteps {S : Type} : List (S → S) → S → S
  | [], s => s
  | f :: fs, s => runSteps fs (f s)

/-- Build abstract `Region S` list from parallel `RegionSpec` and step functions. -/
def buildRegions {S : Type} (holds : Nat → S → Prop) (slotVal : Nat → S → Nat) :
    List RegionSpec → List (S → S) → List (Region S)
  | [], _ => []
  | _, [] => []
  | r :: rs, f :: fs =>
    { name := r.name
      pre := fun s => ∀ fid ∈ r.reqFacts, holds fid s
      post := fun s => ∀ fid ∈ r.ensFacts, holds fid s
      frame := fun s1 s2 => ∀ slot, slot ∉ r.modSlots → slotVal slot s2 = slotVal slot s1
      step := f } :: buildRegions holds slotVal rs fs

private theorem runRegions_buildRegions {S : Type} (holds : Nat → S → Prop) (slotVal : Nat → S → Nat) :
    ∀ (specs : List RegionSpec) (steps : List (S → S)) (s : S),
      specs.length = steps.length →
      runRegions (buildRegions holds slotVal specs steps) s = runSteps steps s
  | [], [], _, _ => rfl
  | _ :: rs, _ :: fs, s, hlen => by
    simp only [buildRegions, runRegions, runSteps]
    exact runRegions_buildRegions holds slotVal rs fs _ (by simpa using hlen)
  | [], _ :: _, _, hlen => by simp at hlen
  | _ :: _, [], _, hlen => by simp at hlen

/-- **Theorem `checkRegionPlanB_sound`**: if `checkRegionPlanB plan = true` and each concrete
region step satisfies `ConcreteRegionSound`, then executing all regions in sequence guarantees
every goal fact `f ∈ plan.goalFacts` AND preserves every protected frame slot
`slot ∈ plan.protectedSlots`! -/
theorem checkRegionPlanB_sound {S : Type} (holds : Nat → S → Prop) (slotVal : Nat → S → Nat)
    (plan : RegionPlanSpec) (steps : List (S → S))
    (hchk : checkRegionPlanB plan = true)
    (hlen : plan.regions.length = steps.length)
    (hlocal : ∀ i (hi : i < plan.regions.length) (hsi : i < steps.length),
      ConcreteRegionSound holds slotVal plan.regions[i] steps[i])
    (s0 : S) (hinit : ∀ f ∈ plan.entryFacts, holds f s0) :
    (∀ f ∈ plan.goalFacts, holds f (runSteps steps s0)) ∧
    (∀ slot ∈ plan.protectedSlots, slotVal slot (runSteps steps s0) = slotVal slot s0) := by
  let globalFrame : S → S → Prop :=
    fun s1 s2 => ∀ slot ∈ plan.protectedSlots, slotVal slot s2 = slotVal slot s1
  have hvalid : ∀ (curFacts : List Nat) (rs : List RegionSpec) (fs : List (S → S)),
      checkRegionSpecsLoop plan.protectedSlots plan.goalFacts curFacts rs = true →
      rs.length = fs.length →
      (∀ i (hi : i < rs.length) (hsi : i < fs.length),
        ConcreteRegionSound holds slotVal rs[i] fs[i]) →
      ValidRegionChain globalFrame
        (fun s => ∀ f ∈ curFacts, holds f s)
        (fun s => ∀ f ∈ plan.goalFacts, holds f s)
        (buildRegions holds slotVal rs fs) := by
    intro curFacts rs
    induction rs generalizing curFacts with
    | nil =>
      intro fs hloop hle _
      cases fs with
      | nil =>
        intro s hs f hf
        unfold checkRegionSpecsLoop factsCoverB at hloop
        have hmem : f ∈ curFacts :=
          List.contains_iff_mem.mp ((List.all_eq_true.mp hloop) f hf)
        exact hs f hmem
      | cons _ _ => simp at hle
    | cons r rest ih =>
      intro fs hloop hle hloc
      cases fs with
      | nil => simp at hle
      | cons f frest =>
        unfold checkRegionSpecsLoop at hloop
        simp only [Bool.and_eq_true] at hloop
        obtain ⟨⟨hcov, hfr⟩, hrestLoop⟩ := hloop
        simp only [buildRegions, ValidRegionChain]
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro s hs fid hfid
          have hmem : fid ∈ curFacts :=
            List.contains_iff_mem.mp ((List.all_eq_true.mp hcov) fid hfid)
          exact hs fid hmem
        · exact hloc 0 (by simp) (by simp)
        · intro s1 s2 hstepFr slot hslot
          unfold frameDisjointB at hfr
          have hnotMod : slot ∉ r.modSlots := by
            have hb := (List.all_eq_true.mp hfr) slot hslot
            simp only [Bool.not_eq_true'] at hb
            intro hmem
            have ht := List.contains_iff_mem.mpr hmem
            rw [ht] at hb
            cases hb
          exact hstepFr slot hnotMod
        · apply ih r.ensFacts frest hrestLoop (by simpa using hle)
          intro i hi hsi
          exact hloc (i + 1) (by simpa using hi) (by simpa using hsi)
  let absPlan : RegionPlan S := {
    regions := buildRegions holds slotVal plan.regions steps
    entryPre := fun s => ∀ f ∈ plan.entryFacts, holds f s
    exitPost := fun s => ∀ f ∈ plan.goalFacts, holds f s
    globalFrame := globalFrame
  }
  have hres := regionChain_sound absPlan
    (fun s _ _ => rfl)
    (fun a b c hab hbc slot hslot => (hbc slot hslot).trans (hab slot hslot))
    (hvalid plan.entryFacts plan.regions steps hchk hlen hlocal)
    s0 hinit
  rw [runRegions_buildRegions holds slotVal plan.regions steps s0 hlen] at hres
  exact hres

end AIRLean.Prove.RegionSlice
