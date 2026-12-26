import AIRLean.Coverage.Rules
import Std.Data.HashMap
import Std.Data.HashSet

/-!
# Coverage block facts from run inputs (`AIRLean.Coverage.Run`)
-/

namespace AIRLean.Coverage
open Std

abbrev Key := Nat × Nat × Nat

structure LaunchIn where
  key : Key
  sig : Nat
  total : Nat
  skipped : Bool
  apple : Bool
  deriving Repr

structure RepIn where
  key : Key
  sig : Nat
  how : String
  unsupported : String
  error : String
  ll : Bool
  run : Nat
  timeLimited : Bool
  exact : Bool
  deriving Repr

structure ReplayIn where
  key : Key
  status : String
  exact : Bool
  why : String
  deriving Repr

structure RunIn where
  launches : List LaunchIn
  only : Option (List Key)
  unchanged : List Key
  reports : List RepIn
  replays : List ReplayIn
  repOf : List (Key × Key) := []

def replayGap (status : String) (exact : Bool) (why : String) : String :=
  if status == "not-replayable" then (if why.isEmpty then "not replayable" else "not replayable: " ++ why)
  else if status == "duplicate-exact" then "duplicate launch signature"
  else if !(status == "ok" || status == "validation" || status == "duplicate") then
    (if status == "timeout" then "replay timed out" else "replay failed")
  else if !exact then "inputs not reconstructed"
  else if status == "duplicate" then "duplicate launch signature"
  else ""

def selOf (only : Option (List Key)) (unchanged : List Key) (k : Key) : Sel :=
  match only with
  | some ks => if ks.contains k then .chosen else if unchanged.contains k then .unchanged else .filtered
  | none => .chosen

def lastOf {α κ} [BEq κ] [Hashable κ] (f : α → κ) (xs : List α) : HashMap κ α :=
  xs.foldl (fun m x => m.insert (f x) x) {}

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

def replayFailed (r : RunIn) : List (String × Nat) :=
  tally ((r.replays.filter fun x => x.status == "error" || x.status == "timeout").map
    fun x => replayGap x.status true x.why)

theorem runFacts_length (r : RunIn) : (runFacts r).length = r.launches.length := by simp [runFacts]

theorem runFacts_sel (r : RunIn) (i : Nat) (h : i < r.launches.length) :
    ((runFacts r)[i]'(by simpa [runFacts_length] using h)).sel =
      selOf r.only r.unchanged (r.launches[i]'h).key := by
  simp [runFacts]

theorem replayGap_empty (s : String) (e : Bool) (w : String) (h : replayGap s e w = "") :
    (s = "ok" ∨ s = "validation") ∧ e = true := by
  unfold replayGap at h; repeat' split at h
  all_goals first
    | exact absurd h (by decide)
    | (have hl := congrArg String.length h; simp at hl; done)
    | (by_cases hs : s = "ok" <;> simp_all)

theorem lastOf_mem {α κ} [BEq κ] [Hashable κ] [LawfulBEq κ] [LawfulHashable κ] (f : α → κ)
    (xs : List α) (k : κ) (x : α) (h : (lastOf f xs)[k]? = some x) : x ∈ xs ∧ f x = k := by
  suffices ∀ (m : HashMap κ α), (∀ y, m[k]? = some y → y ∈ xs ∧ f y = k) →
      ∀ ys : List α, (∀ y ∈ ys, y ∈ xs) → (ys.foldl (fun m x => m.insert (f x) x) m)[k]? = some x →
        x ∈ xs ∧ f x = k from this {} (by simp) xs (fun _ hy => hy) h
  intro m hm ys; induction ys generalizing m with
  | nil => exact fun _ => hm x
  | cons y _ ih =>
    intro hys h
    refine ih _ (fun z hz => ?_) (fun z hz => hys z (.tail _ hz)) h
    rw [HashMap.getElem?_insert] at hz
    split at hz
    · rename_i he; cases hz; exact ⟨hys _ (.head _), eq_of_beq he⟩
    · exact hm z hz

theorem replay_of_appleReplayed (sem : Bool) (f : Fact) (h : classify sem f = .appleReplayed) :
    f.replay = some "" := by
  obtain ⟨sel, rep, skipped, replay⟩ := f
  cases sel <;> cases sem <;> cases rep <;> simp [classify] at h
  split at h
  · unfold ranCls at h; split at h
    · cases h
    · split at h <;> split at h <;> cases h
  · unfold stopCls at h; dsimp only at h; split at h
    · split at h
      · cases replay <;> simp_all [noReplay]
      · cases h
    · cases h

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
