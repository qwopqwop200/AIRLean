import AIRLean.Coverage.Rules
import Std.Data.HashMap
import Std.Data.HashSet

/-!
# The facts of the coverage block from what a run gathered

`AIRLean.Coverage.claims` counts the coverage block from one `Fact` per launch. Here the facts
themselves are computed, from what the run collected without judging it (`analyze.coverage`
sends it, `airlean/lean/covcheck.py`):

* each recorded launch: its key (pid, epoch, seq), the number of its launch signature
  (`pipeline.launch_signature`: the launches the interpreter runs once), its threadgroups, whether
  the recorder kept its snapshots, whether its code is Apple's (`pipeline.apple_origin`);
* the launches the filters chose (`only`, none: all) and those `--changed-since` left out;
* each interpreter report: the key and signature of the launch it ran, and what it says;
* each stage A result: the key of its launch, its status, whether its inputs were exact, why it
  could not replay.

`runFacts` decides what Python once decided (`analyze.coverage`, replay_gap): what the
filters did with a launch, which report stands for it and whether it is the launch's own run,
why stage A's result does not count as a replay of an Apple launch, and which stage A replays
failed. `runFacts_length` and `runFacts_sel` below are about these definitions.
-/

namespace AIRLean.Coverage
open Std

/-- A launch's key: pid, epoch, seq (`Dispatch.key()`). -/
abbrev Key := Nat × Nat × Nat

/-- One recorded launch as the run saw it. -/
structure LaunchIn where
  key : Key
  /-- the number of its launch signature -/
  sig : Nat
  /-- threadgroups in its grid -/
  total : Nat
  /-- recorded without snapshots -/
  skipped : Bool
  /-- Apple code (`pipeline.apple_origin`) -/
  apple : Bool
  deriving Repr

/-- One interpreter report (`pipeline.DispatchReport`) of the launch `key`, signature `sig`. -/
structure RepIn where
  key : Key
  sig : Nat
  how : String
  unsupported : String
  error : String
  ll : Bool
  /-- threadgroups the interpreter ran -/
  run : Nat
  timeLimited : Bool
  exact : Bool
  deriving Repr

/-- One stage A result (`gpucheck.GpuCheck`, or the result cache's) of the launch `key`. -/
structure ReplayIn where
  key : Key
  status : String
  exact : Bool
  /-- why it could not replay (`not-replayable`) -/
  why : String
  deriving Repr

/-- What a run gathered. -/
structure RunIn where
  launches : List LaunchIn
  /-- the launches the filters chose; none: all -/
  only : Option (List Key)
  /-- the launches `--changed-since` left out -/
  unchanged : List Key
  reports : List RepIn
  replays : List ReplayIn
  /-- optional `(launch_key, representative_key)` mapping for data-dep split buckets -/
  repOf : List (Key × Key) := []

/-- Why stage A's result does not count as a replay of an Apple launch in the coverage block;
`""` when it does (formerly Python's replay_gap). A launch stage A skipped because it
already replayed its signature is only a duplicate: neither validation nor the sentinel guards
ran on its data. -/
def replayGap (status : String) (exact : Bool) (why : String) : String :=
  if status == "not-replayable" then
    (if why.isEmpty then "not replayable" else "not replayable: " ++ why)
  else if status == "duplicate-exact" then "duplicate launch signature"
  else if !(status == "ok" || status == "validation" || status == "duplicate") then
    (if status == "timeout" then "replay timed out" else "replay failed")
  else if !exact then "inputs not reconstructed"
  else if status == "duplicate" then "duplicate launch signature"
  else ""

/-- What the filters did with launch `k`. -/
def selOf (only : Option (List Key)) (unchanged : List Key) (k : Key) : Sel :=
  match only with
  | some ks => if ks.contains k then .chosen else if unchanged.contains k then .unchanged else .filtered
  | none => .chosen

/-- The last element of `xs` with key `f x` for each key. -/
def lastOf {α κ} [BEq κ] [Hashable κ] (f : α → κ) (xs : List α) : HashMap κ α :=
  xs.foldl (fun m x => m.insert (f x) x) {}

/-- The facts of the launches of `r`, in order: the report of a launch's signature (the last
one, as a dict keyed by signature keeps), which is its own run when it ran this launch and no
other launch has its key (an exec recorded before format 1.1); for an Apple launch (one whose key
an Apple launch has), why stage A did not replay it (the last result of its key; `"no GPU
replay"` when it has none). -/
def runFacts (r : RunIn) : List Fact :=
  let byKeySig := lastOf (fun x => (x.key, x.sig)) r.reports
  let bySig := lastOf (·.sig) r.reports
  let repMap := lastOf Prod.fst r.repOf
  let byKey := lastOf (·.key) r.replays
  let count : HashMap Key Nat := r.launches.foldl (fun m l => m.insert l.key (m.getD l.key 0 + 1)) {}
  let apple : HashSet Key := r.launches.foldl (fun s l => if l.apple then s.insert l.key else s) {}
  r.launches.map fun l =>
    let repByMap := (repMap[l.key]?).bind fun (_, rk) => byKeySig[(rk, l.sig)]?
    let rep := (byKeySig[(l.key, l.sig)]? <|> repByMap <|> bySig[l.sig]?).map fun x =>
      { how := x.how, unsupported := x.unsupported, error := x.error, ll := x.ll,
        own := x.key == l.key && count.getD l.key 0 == 1, run := x.run, total := l.total,
        timeLimited := x.timeLimited, exact := x.exact : Rep }
    let replay := if apple.contains l.key then
        some (byKey[l.key]?.elim noReplay fun x => replayGap x.status x.exact x.why)
      else none
    { sel := selOf r.only r.unchanged l.key, rep, skipped := l.skipped, replay }

/-- The stage A replays that failed or timed out, by reason (Python's `replay_failed`). -/
def replayFailed (r : RunIn) : List (String × Nat) :=
  tally ((r.replays.filter fun x => x.status == "error" || x.status == "timeout").map
    fun x => replayGap x.status true x.why)

theorem runFacts_length (r : RunIn) : (runFacts r).length = r.launches.length := by
  simp [runFacts]

/-- A launch the filters chose is counted by what the interpreter did with it; one they left
out is a gap for that reason, whatever the interpreter or stage A did. -/
theorem runFacts_sel (r : RunIn) (i : Nat) (h : i < r.launches.length) :
    ((runFacts r)[i]'(by simpa [runFacts_length] using h)).sel =
      selOf r.only r.unchanged (r.launches[i]'h).key := by
  simp [runFacts]

/-- A result counts as a replay only when stage A ran (`ok`, or `validation` findings) on exact
inputs. -/
theorem replayGap_empty (s : String) (e : Bool) (w : String) (h : replayGap s e w = "") :
    (s = "ok" ∨ s = "validation") ∧ e = true := by
  unfold replayGap at h
  split at h
  · split at h
    · exact absurd h (by decide)
    · have := congrArg String.length h
      simp at this
  · split at h
    · exact absurd h (by decide)
    · split at h
      · split at h <;> exact absurd h (by decide)
      · split at h
        · exact absurd h (by decide)
        · split at h
          · exact absurd h (by decide)
          · by_cases hs : s = "ok" <;> simp_all

theorem lastOf_mem {α κ} [BEq κ] [Hashable κ] [LawfulBEq κ] [LawfulHashable κ] (f : α → κ)
    (xs : List α) (k : κ) (x : α) (h : (lastOf f xs)[k]? = some x) : x ∈ xs ∧ f x = k := by
  suffices ∀ (m : HashMap κ α), (∀ y, m[k]? = some y → y ∈ xs ∧ f y = k) →
      ∀ ys : List α, (∀ y ∈ ys, y ∈ xs) → (ys.foldl (fun m x => m.insert (f x) x) m)[k]? = some x →
        x ∈ xs ∧ f x = k from
    this {} (by simp) xs (fun _ hy => hy) h
  intro m hm ys
  induction ys generalizing m with
  | nil => intro _ h; exact hm x h
  | cons y ys ih =>
    intro hys h
    refine ih _ ?_ (fun z hz => hys z (List.mem_cons_of_mem _ hz)) h
    intro z hz
    rw [HashMap.getElem?_insert] at hz
    split at hz
    · rename_i he
      cases hz
      exact ⟨hys _ List.mem_cons_self, eq_of_beq he⟩
    · exact hm z hz

theorem replay_of_appleReplayed (sem : Bool) (f : Fact) (h : classify sem f = .appleReplayed) :
    f.replay = some "" := by
  obtain ⟨sel, rep, skipped, replay⟩ := f
  cases sel <;> cases sem <;> cases rep <;> simp [classify] at h
  rename_i r
  split at h
  · unfold ranCls at h
    repeat' split at h
    all_goals cases h
  · unfold stopCls at h
    split at h
    · split at h
      · rename_i he
        cases replay <;> simp_all [noReplay]
      · cases h
    · cases h

/-- A launch is counted as Apple code that stage A replayed only when a stage A result of that
very launch ran (`ok` or `validation`) on exact inputs. -/
theorem appleReplayed_replayed (sem : Bool) (r : RunIn) (i : Nat) (hi : i < r.launches.length)
    (h : classify sem ((runFacts r)[i]'(by simpa [runFacts_length] using hi)) = .appleReplayed) :
    ∃ x ∈ r.replays, x.key = (r.launches[i]'hi).key ∧ (x.status = "ok" ∨ x.status = "validation") ∧
      x.exact = true := by
  have hr := replay_of_appleReplayed sem _ h
  simp only [runFacts, List.getElem_map] at hr
  split at hr
  · cases hm : (lastOf (·.key) r.replays)[(r.launches[i]'hi).key]? with
    | none => simp [hm, noReplay] at hr
    | some x =>
      simp only [hm, Option.elim_some, Option.some.injEq] at hr
      obtain ⟨hx, hk⟩ := lastOf_mem _ _ _ _ hm
      exact ⟨x, hx, hk, replayGap_empty _ _ _ hr⟩
  · cases hr

end AIRLean.Coverage
