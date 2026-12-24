import AIRLean.Sem.GroupSpec
import Lean.Data.Json

/-!
# Guided counterexample schedule replay (`ReplayPrefix`)

When a race or synchronisation bug only manifests under a non-default interleaving of threads or
SIMD-group collectives, a `ReplayPrefix` records a deterministic schedule prefix (`List Group.Choice`)
targeted at a specific threadgroup (`targetTg`) and witness line (`witnessLine`), along with a
canonical JSON encoding for transport between Python searchers and Lean replay checkers.

## Theorems
* `ReplayPrefix.fromJson_toJson` — `fromJson` is an exact left inverse of `toJson` for every
  `ReplayPrefix`.
* `ReplayPrefix.replayWithPrefix_clean_det` — for any clean run (`Group.TableExcl`, no atomics,
  fences or notes) under `GroupSpec`, replaying with *any* `ReplayPrefix` that finishes cleanly
  yields the exact same final thread states and shared memory as the default schedule (`[]`),
  proving that guided schedule exploration can never introduce false positives on race-free runs.
-/

namespace AIRLean.Sem
open Lean
open AIRLean.Sem.Group

/-- A guided schedule prefix targeting threadgroup `targetTg` and source/AIR line `witnessLine`. -/
structure ReplayPrefix where
  targetTg : Nat
  witnessLine : Nat
  choices : List Group.Choice
  deriving Repr, DecidableEq, Inhabited

namespace ReplayPrefix

/-! ## JSON serialization and deserialization -/

/-- Encode a single scheduler choice: `.run t` as `["run", t]`, `.fire sg` as `["fire", sg]`. -/
def choiceToJson : Group.Choice → Json
  | .run t => .arr #[.str "run", .num (JsonNumber.fromNat t)]
  | .fire sg => .arr #[.str "fire", .num (JsonNumber.fromNat sg)]

/-- Decode a single scheduler choice from `["run", t]` or `["fire", sg]`. -/
def choiceFromJson : Json → Except String Group.Choice
  | .arr #[.str "run", j] => do
    let t ← j.getNat?
    pure (.run t)
  | .arr #[.str "fire", j] => do
    let sg ← j.getNat?
    pure (.fire sg)
  | _ => .error "expected [\"run\", n] or [\"fire\", n]"

/-- Decode a JSON array of scheduler choices. -/
def choicesFromJson : Json → Except String (List Group.Choice)
  | .arr xs => xs.toList.mapM choiceFromJson
  | _ => .error "expected JSON array of choices"

/-- Serialize a `ReplayPrefix` to a JSON object. -/
def toJson (p : ReplayPrefix) : Json :=
  Json.mkObj [
    ("targetTg", .num (JsonNumber.fromNat p.targetTg)),
    ("witnessLine", .num (JsonNumber.fromNat p.witnessLine)),
    ("choices", .arr (p.choices.map choiceToJson).toArray)
  ]

/-- Deserialize a `ReplayPrefix` from a JSON object. -/
def fromJson (j : Json) : Except String ReplayPrefix := do
  let targetTg ← (← j.getObjVal? "targetTg").getNat?
  let witnessLine ← (← j.getObjVal? "witnessLine").getNat?
  let choices ← choicesFromJson (← j.getObjVal? "choices")
  pure { targetTg, witnessLine, choices }

instance : ToJson ReplayPrefix := ⟨ReplayPrefix.toJson⟩
instance : FromJson ReplayPrefix := ⟨ReplayPrefix.fromJson⟩

theorem choiceFromJson_choiceToJson (c : Group.Choice) :
    choiceFromJson (choiceToJson c) = .ok c := by
  cases c <;> rfl

theorem mapM_choiceFromJson_choiceToJson :
    ∀ cs : List Group.Choice, (cs.map choiceToJson).mapM choiceFromJson = .ok cs
  | [] => rfl
  | c :: cs => by
    simp only [List.map_cons, List.mapM_cons, choiceFromJson_choiceToJson,
      mapM_choiceFromJson_choiceToJson cs]
    rfl

theorem choicesFromJson_choicesToJson (cs : List Group.Choice) :
    choicesFromJson (.arr (cs.map choiceToJson).toArray) = .ok cs := by
  simp only [choicesFromJson]
  exact mapM_choiceFromJson_choiceToJson cs

/-- **Exact JSON roundtrip.** Decoding an encoded `ReplayPrefix` recovers it verbatim. -/
theorem fromJson_toJson (p : ReplayPrefix) :
    ReplayPrefix.fromJson p.toJson = .ok p := by
  cases p with
  | mk tg wl cs =>
    let p0 : ReplayPrefix := ⟨tg, wl, cs⟩
    have htg : p0.toJson.getObjVal? "targetTg" = .ok (.num (JsonNumber.fromNat tg)) := rfl
    have hwl : p0.toJson.getObjVal? "witnessLine" = .ok (.num (JsonNumber.fromNat wl)) := rfl
    have hcs : p0.toJson.getObjVal? "choices" = .ok (.arr (cs.map choiceToJson).toArray) := rfl
    have hnat : ∀ n : Nat, (Json.num (JsonNumber.fromNat n)).getNat? = .ok n := fun _ => rfl
    show ReplayPrefix.fromJson p0.toJson = .ok p0
    simp only [ReplayPrefix.fromJson, bind, Except.bind, htg, hwl, hcs, hnat,
      choicesFromJson_choicesToJson, pure, Except.pure]
    rfl

/-! ## Schedule builders and guided replay -/

/-- Run thread `t1` for `k1` steps followed by thread `t2` for `k2` steps. -/
def interleavePair (t1 t2 k1 k2 : Nat) : List Group.Choice :=
  List.replicate k1 (.run t1) ++ List.replicate k2 (.run t2)

theorem interleavePair_length (t1 t2 k1 k2 : Nat) :
    (interleavePair t1 t2 k1 k2).length = k1 + k2 := by
  simp [interleavePair]

/-- Alternate between thread `t1` and thread `t2` for `rounds` turns (`2 * rounds` moves). -/
def alternatePair (t1 t2 : Nat) : Nat → List Group.Choice
  | 0 => []
  | rounds + 1 => .run t1 :: .run t2 :: alternatePair t1 t2 rounds

theorem alternatePair_length (t1 t2 rounds : Nat) :
    (alternatePair t1 t2 rounds).length = 2 * rounds := by
  induction rounds with
  | zero => rfl
  | succ r ih => simp [alternatePair, ih]; omega

/-- Replay a threadgroup state under the guided schedule prefix `pref`. -/
def replayWithPrefix {σ M : Type} [Inhabited σ] [Inhabited M]
    (next : σ → Group.Yield σ M) (mem : Group.Mem M) (fuel : Nat)
    (st : Group.St σ M) (pref : ReplayPrefix) :
    Except (Group.Stopped σ M) (Group.St σ M × Bool) :=
  Group.loop next mem fuel st pref.choices

/-- **Guided schedule replay determinism on clean runs.**
For any clean run under the default schedule (`[]`) whose access table passes `Group.TableExcl`,
replaying from the same start state with *any* `ReplayPrefix` that finishes cleanly yields the
exact same final thread states and shared memory. Direct corollary of `Group.sched_indep`. -/
theorem replayWithPrefix_clean_det {σ M : Type} [Inhabited σ] [Inhabited M]
    (next : σ → Group.Yield σ M) (mem : Group.Mem M) (get : M → Group.Loc → UInt8)
    {n : Nat} (hn : 0 < n) (hL : Group.Lawful mem get) {init : Nat → σ} {tg : Nat}
    {m : M} {log : Array Group.Row} {notes : Array Group.Note} {syncs fuel fuel' : Nat}
    {pref : ReplayPrefix} {st st' : Group.St σ M}
    (h : Group.loop next mem fuel (Group.start next init n tg m log notes syncs) [] = .ok (st, true))
    (hsy : st.syncs = syncs) (hno : st.notes.size = notes.size) (hT : Group.TableExcl st.log.toList)
    (h' : replayWithPrefix next mem fuel' (Group.start next init n tg m log notes syncs) pref =
      .ok (st', true))
    (hsy' : st'.syncs = syncs) (hno' : st'.notes.size = notes.size) :
    Group.toS st'.ths = Group.toS st.ths ∧ get st'.mem = get st.mem :=
  Group.sched_indep next mem get hn hL h hsy hno hT h' hsy' hno'

end ReplayPrefix

end AIRLean.Sem
