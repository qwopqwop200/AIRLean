import Lean.Data.Json
import AIRLean.Prove.RelSim

/-!
# Sequential Multi-Dispatch Fusion Equivalence Verifier (`AIRLean.Prove.ChainEquiv`)

Models sequential multi-dispatch GPU kernel chains (`N`-to-`1` and `M`-to-`N` kernel fusion):

* `DispatchStep V`: a single Metal compute dispatch reading/writing buffer IDs with a deterministic
  memory transition `exec : BufMem V → BufMem V` and a decidable safety predicate `isSafe`.
* `ChainState V`: buffer memory map across observable + intermediate scratch buffers together with
  a latching `safe : Bool` flag (any unsafe intermediate step permanently fails the chain).
* `runChain`: executes a list of dispatches sequentially.
* `ChainFusionCert`: JSON-serializable certificate attesting equivalence of `[k1, ..., km]` vs
  `[f1, ..., fn]` on observable output buffers (`obsOutBufs`) while intermediate scratch buffers
  (`scratchBufs`, disjoint from `obsOutBufs`) are eliminated/fused, with all intermediate safety
  obligations conjoined.

## Headline theorems
* `chainEquiv_sound` — a verified `ChainFusionCert` + semantic witness guarantees observable output
  equality on all inputs and safety of every step in both chains.
* `chainEquiv_trans` — transitivity of `ChainEquiv` across multi-stage M-to-N fusion rewrites.
* `chainSafety_conjoined` — any unsafe intermediate step fails the chain certificate (and
  `runChain_unsafe_step_fails` proves any unsafe runtime step fails `runChain`).
-/

namespace AIRLean.Prove.ChainEquiv

open Lean

/-- Logical buffer identifier across a multi-dispatch graph. -/
abbrev BufId := Nat

/-- Flat buffer-indexed memory map `(bufId, elementOrByteOffset) → V`. -/
abbrev BufMem (V : Type) := BufId → Nat → V

/-- A single sequential GPU compute dispatch step. -/
structure DispatchStep (V : Type) where
  name : String
  readBufs : List BufId
  writeBufs : List BufId
  exec : BufMem V → BufMem V
  isSafe : BufMem V → Bool

/-- Execution state of a multi-dispatch chain across observable and intermediate buffers.
`safe` is latching: once any intermediate dispatch violates safety, `safe` stays `false`. -/
structure ChainState (V : Type) where
  mem : BufMem V
  safe : Bool := true

/-- Execute one dispatch step, conjoining its safety check with prior chain safety. -/
def runStep {V : Type} (st : ChainState V) (d : DispatchStep V) : ChainState V :=
  { mem := d.exec st.mem
    safe := st.safe && d.isSafe st.mem }

/-- Execute a sequential chain of dispatches `[k1, ..., km]`. -/
def runChain {V : Type} : List (DispatchStep V) → ChainState V → ChainState V
  | [], st => st
  | d :: ds, st => runChain ds (runStep st d)

/-- Observable equality restricted to the declared output buffers `obs`. Intermediate scratch
buffers outside `obs` may be eliminated, fused into registers/threadgroup memory, or differ. -/
def obsEq {V : Type} (obs : List BufId) (m1 m2 : BufMem V) : Prop :=
  ∀ b ∈ obs, ∀ off : Nat, m1 b off = m2 b off

/-- Full semantic equivalence of two dispatch chains `[k1, ..., km]` and `[f1, ..., fn]` on
observable output buffers `obs`: for every input memory, both chains execute every step safely
and agree bit-for-bit on all buffers in `obs`. -/
def ChainEquiv {V : Type} (obs : List BufId) (c1 c2 : List (DispatchStep V)) : Prop :=
  ∀ m : BufMem V,
    (runChain c1 ⟨m, true⟩).safe = true ∧
    (runChain c2 ⟨m, true⟩).safe = true ∧
    obsEq obs (runChain c1 ⟨m, true⟩).mem (runChain c2 ⟨m, true⟩).mem

/-! ## Execution & observational-equality lemmas -/

theorem runChain_nil {V : Type} (st : ChainState V) :
    runChain [] st = st := rfl

theorem runChain_cons {V : Type} (d : DispatchStep V) (ds : List (DispatchStep V))
    (st : ChainState V) :
    runChain (d :: ds) st = runChain ds (runStep st d) := rfl

theorem runChain_append {V : Type} (c1 c2 : List (DispatchStep V)) (st : ChainState V) :
    runChain (c1 ++ c2) st = runChain c2 (runChain c1 st) := by
  induction c1 generalizing st with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.cons_append, runChain]
    exact ih (runStep st d)

theorem runChain_safe_false {V : Type} (ds : List (DispatchStep V)) (st : ChainState V)
    (hf : st.safe = false) :
    (runChain ds st).safe = false := by
  induction ds generalizing st with
  | nil => exact hf
  | cons d rest ih =>
    simp only [runChain]
    apply ih
    simp [runStep, hf]

theorem runChain_safe_of_all {V : Type} (ds : List (DispatchStep V)) (st : ChainState V)
    (hs : st.safe = true) (hall : ∀ d ∈ ds, ∀ m, d.isSafe m = true) :
    (runChain ds st).safe = true := by
  induction ds generalizing st with
  | nil => exact hs
  | cons d rest ih =>
    simp only [runChain]
    apply ih
    · simp only [runStep, hs, hall d (.head rest) st.mem, Bool.and_self]
    · intro d' hd' m
      exact hall d' (.tail d hd') m

/-- Any unsafe intermediate step `d` in `pre ++ [d] ++ post` causes the entire chain to fail safety. -/
theorem runChain_unsafe_step_fails {V : Type} (pre post : List (DispatchStep V))
    (d : DispatchStep V) (st : ChainState V)
    (hunsafe : d.isSafe (runChain pre st).mem = false) :
    (runChain (pre ++ d :: post) st).safe = false := by
  rw [runChain_append, runChain_cons]
  apply runChain_safe_false
  simp [runStep, hunsafe]

theorem obsEq_refl {V : Type} (obs : List BufId) (m : BufMem V) : obsEq obs m m :=
  fun _ _ _ => rfl

theorem obsEq_symm {V : Type} {obs : List BufId} {m1 m2 : BufMem V} (h : obsEq obs m1 m2) :
    obsEq obs m2 m1 :=
  fun b hb off => (h b hb off).symm

theorem obsEq_trans {V : Type} {obs : List BufId} {m1 m2 m3 : BufMem V}
    (h12 : obsEq obs m1 m2) (h23 : obsEq obs m2 m3) :
    obsEq obs m1 m3 :=
  fun b hb off => (h12 b hb off).trans (h23 b hb off)

/-- Reflexivity of `ChainEquiv` for safe chains. -/
theorem chainEquiv_refl {V : Type} (obs : List BufId) (c : List (DispatchStep V))
    (hsafe : ∀ m, (runChain c ⟨m, true⟩).safe = true) :
    ChainEquiv obs c c :=
  fun m => ⟨hsafe m, hsafe m, obsEq_refl obs _⟩

/-- Symmetry of `ChainEquiv`. -/
theorem chainEquiv_symm {V : Type} {obs : List BufId} {c1 c2 : List (DispatchStep V)}
    (h : ChainEquiv obs c1 c2) :
    ChainEquiv obs c2 c1 := by
  intro m
  obtain ⟨hs1, hs2, heq⟩ := h m
  exact ⟨hs2, hs1, obsEq_symm heq⟩

/-- **Transitivity of `ChainEquiv`**: composing two verified fusion rewrites `c1 ~ c2` and
`c2 ~ c3` on observable output buffers `obs` yields `c1 ~ c3` (enabling multi-stage M-to-N
fusion chains). -/
theorem chainEquiv_trans {V : Type} {obs : List BufId}
    {c1 c2 c3 : List (DispatchStep V)}
    (h12 : ChainEquiv obs c1 c2) (h23 : ChainEquiv obs c2 c3) :
    ChainEquiv obs c1 c3 := by
  intro m
  obtain ⟨hs1, _, heq12⟩ := h12 m
  obtain ⟨_, hs3, heq23⟩ := h23 m
  exact ⟨hs1, hs3, obsEq_trans heq12 heq23⟩

/-! ## Executable `ChainFusionCert` & Soundness -/

/-- Metadata and verified safety bit for one dispatch in a `ChainFusionCert`. -/
structure StepCert where
  name : String
  readBufs : List BufId
  writeBufs : List BufId
  safetyOk : Bool
  airSha256 : String := ""
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Certificate for fusing sequential chain `baseSteps = [k1, ..., km]` into
`fusedSteps = [f1, ..., fn]`, preserving `obsOutBufs` while eliminating `scratchBufs`. -/
structure ChainFusionCert where
  obsOutBufs : List BufId
  scratchBufs : List BufId
  baseSteps : List StepCert
  fusedSteps : List StepCert
  equivVerified : Bool
  deriving Repr, BEq, DecidableEq, Inhabited

/-- True when `obs` and `scratch` share no buffer IDs. -/
def disjointBufs (obs scratch : List BufId) : Bool :=
  obs.all (fun b => !scratch.contains b)

/-- True when every step in `steps` passed safety verification. -/
def allStepsSafe (steps : List StepCert) : Bool :=
  steps.all (fun s => s.safetyOk)

/-- Pure Lean executable decision rule for a `ChainFusionCert`. -/
def checkChainFusionCert (cert : ChainFusionCert) : Bool :=
  !cert.obsOutBufs.isEmpty &&
  !cert.baseSteps.isEmpty &&
  !cert.fusedSteps.isEmpty &&
  disjointBufs cert.obsOutBufs cert.scratchBufs &&
  allStepsSafe cert.baseSteps &&
  allStepsSafe cert.fusedSteps &&
  cert.equivVerified

/-- Semantic witness connecting a `ChainFusionCert` to concrete baseline & fused dispatch chains. -/
structure ChainFusionWitness (V : Type) (cert : ChainFusionCert) where
  baseChain : List (DispatchStep V)
  fusedChain : List (DispatchStep V)
  baseSafeSound : allStepsSafe cert.baseSteps = true → ∀ d ∈ baseChain, ∀ m, d.isSafe m = true
  fusedSafeSound : allStepsSafe cert.fusedSteps = true → ∀ d ∈ fusedChain, ∀ m, d.isSafe m = true
  equivSound : cert.equivVerified = true →
    ∀ m : BufMem V,
      obsEq cert.obsOutBufs (runChain baseChain ⟨m, true⟩).mem (runChain fusedChain ⟨m, true⟩).mem

/-- Updating a scratch buffer disjoint from `obsOutBufs` never alters observable outputs. -/
theorem scratchElim_obsEq {V : Type} {obs scratch : List BufId}
    (hdisj : disjointBufs obs scratch = true)
    (m : BufMem V) (s : BufId) (hs : s ∈ scratch) (f : Nat → V) :
    obsEq obs m (fun b off => if b = s then f off else m b off) := by
  intro b hb off
  unfold disjointBufs at hdisj
  rw [List.all_eq_true] at hdisj
  have hnot := hdisj b hb
  simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hnot
  have hne : b ≠ s := fun heq => hnot (heq ▸ hs)
  simp [hne]

/-- **Soundness of `ChainFusionCert`**: a verified fusion certificate (`checkChainFusionCert cert = true`)
together with a sound semantic witness guarantees `ChainEquiv cert.obsOutBufs baseChain fusedChain`
(observable output equality on ALL inputs and safety of all steps in both chains). -/
theorem chainEquiv_sound {V : Type} {cert : ChainFusionCert}
    (hchk : checkChainFusionCert cert = true)
    (w : ChainFusionWitness V cert) :
    ChainEquiv cert.obsOutBufs w.baseChain w.fusedChain := by
  unfold checkChainFusionCert at hchk
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hbaseSafe⟩, hfusedSafe⟩, hequiv⟩ := hchk
  intro m
  refine ⟨?_, ?_, w.equivSound hequiv m⟩
  · exact runChain_safe_of_all w.baseChain ⟨m, true⟩ rfl (w.baseSafeSound hbaseSafe)
  · exact runChain_safe_of_all w.fusedChain ⟨m, true⟩ rfl (w.fusedSafeSound hfusedSafe)

/-- **Conjoined safety obligation (`chainSafety_conjoined`)**: any unsafe intermediate step in either
`baseSteps` or `fusedSteps` (`safetyOk = false`) unconditionally fails `checkChainFusionCert`. -/
theorem chainSafety_conjoined (cert : ChainFusionCert)
    (hbad : (∃ s ∈ cert.baseSteps, s.safetyOk = false) ∨
            (∃ s ∈ cert.fusedSteps, s.safetyOk = false)) :
    checkChainFusionCert cert = false := by
  cases h : checkChainFusionCert cert with
  | false => rfl
  | true =>
    exfalso
    unfold checkChainFusionCert at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hbase⟩, hfused⟩, _⟩ := h
    unfold allStepsSafe at hbase hfused
    rw [List.all_eq_true] at hbase hfused
    rcases hbad with ⟨s, hs, hsf⟩ | ⟨s, hs, hsf⟩
    · have ht := hbase s hs
      rw [hsf] at ht
      cases ht
    · have ht := hfused s hs
      rw [hsf] at ht
      cases ht

/-! ## JSON Codecs -/

private def jsonToNat? : Json → Except String Nat
  | .num n =>
    if n.exponent == 0 && n.mantissa ≥ 0 then .ok n.mantissa.toNat
    else .error s!"ChainEquiv: expected non-negative integer, got {n}"
  | other => .error s!"ChainEquiv: expected non-negative integer, got {other.compress}"

private def parseNatList : List Json → Except String (List Nat)
  | [] => .ok []
  | j :: rest => do
    let x ← jsonToNat? j
    let xs ← parseNatList rest
    .ok (x :: xs)

private def getNatList (j : Json) (k : String) : Except String (List Nat) :=
  match j.getObjVal? k with
  | .error _ => .ok []
  | .ok .null => .ok []
  | .ok (.arr a) => parseNatList a.toList
  | .ok v => .error s!"ChainEquiv: {k} is not an array: {v.compress}"

def StepCert.toJson (s : StepCert) : Json :=
  Json.mkObj [
    ("name", .str s.name),
    ("read_bufs", .arr (s.readBufs.map fun (n : Nat) => Json.num n).toArray),
    ("write_bufs", .arr (s.writeBufs.map fun (n : Nat) => Json.num n).toArray),
    ("safety_ok", .bool s.safetyOk),
    ("air_sha256", .str s.airSha256)
  ]

def StepCert.ofJson? (j : Json) : Except String StepCert := do
  let name ← j.getObjValAs? String "name"
  let readBufs ← getNatList j "read_bufs"
  let writeBufs ← getNatList j "write_bufs"
  let safetyOk ← j.getObjValAs? Bool "safety_ok"
  let airSha256 := (j.getObjValAs? String "air_sha256").toOption.getD ""
  .ok { name, readBufs, writeBufs, safetyOk, airSha256 }

private def parseStepList : List Json → Except String (List StepCert)
  | [] => .ok []
  | j :: rest => do
    let x ← StepCert.ofJson? j
    let xs ← parseStepList rest
    .ok (x :: xs)

private def getStepList (j : Json) (k : String) : Except String (List StepCert) :=
  match j.getObjVal? k with
  | .ok (.arr a) => parseStepList a.toList
  | .ok v => .error s!"ChainEquiv: {k} is not an array: {v.compress}"
  | .error e => .error s!"ChainEquiv: missing {k}: {e}"

def ChainFusionCert.toJson (c : ChainFusionCert) : Json :=
  Json.mkObj [
    ("obs_out_bufs", .arr (c.obsOutBufs.map fun (n : Nat) => Json.num n).toArray),
    ("scratch_bufs", .arr (c.scratchBufs.map fun (n : Nat) => Json.num n).toArray),
    ("base_steps", .arr (c.baseSteps.map StepCert.toJson).toArray),
    ("fused_steps", .arr (c.fusedSteps.map StepCert.toJson).toArray),
    ("equiv_verified", .bool c.equivVerified)
  ]

def ChainFusionCert.ofJson? (j : Json) : Except String ChainFusionCert := do
  let obsOutBufs ← getNatList j "obs_out_bufs"
  let scratchBufs ← getNatList j "scratch_bufs"
  let baseSteps ← getStepList j "base_steps"
  let fusedSteps ← getStepList j "fused_steps"
  let equivVerified ← j.getObjValAs? Bool "equiv_verified"
  .ok { obsOutBufs, scratchBufs, baseSteps, fusedSteps, equivVerified }

def verifyChainFusionCertJson (j : Json) : Json :=
  match ChainFusionCert.ofJson? j with
  | .error err =>
    Json.mkObj [("ok", .bool false), ("status", .str "invalid"), ("error", .str err)]
  | .ok cert =>
    let ok := checkChainFusionCert cert
    Json.mkObj [
      ("ok", .bool ok),
      ("status", .str (if ok then "proved" else "rejected")),
      ("base_steps", .num cert.baseSteps.length),
      ("fused_steps", .num cert.fusedSteps.length),
      ("obs_out_bufs", .num cert.obsOutBufs.length),
      ("scratch_bufs_eliminated", .num cert.scratchBufs.length)
    ]

end AIRLean.Prove.ChainEquiv
