import AIRLean.Rec.Sha256

/-!
# Pure Lean 4 Deterministic SHA-256 Cache-Key & LRU Eviction Planner (`AIRLean.Engine.CacheKey`)
-/

namespace AIRLean.Engine.CacheKey

/-- Canonical cache key input covering schema version, kernel, AIR digest, launch parameters, and flags. -/
structure CacheKeyInput where
  schemaVersion : Nat := 1
  kernelName : String
  airSha256 : String
  launchParams : List (String × String) := []
  flags : List (String × String) := []
  deriving Repr, DecidableEq, BEq, Inhabited

/-- Environment flags excluded from cache keys. -/
def nonKeyedFlags : List String :=
  ["AIRLEAN_OUT", "AIRLEAN_CACHE_MAX_GB", "AIRLEAN_CACHE_MODE", "AIRLEAN_SEAL_LOG", "AIRLEAN_CONTENT_STORE"]

private def insertSorted {α : Type} (le : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if le x y then x :: y :: ys else y :: insertSorted le x ys

def sortBy {α : Type} (le : α → α → Bool) (xs : List α) : List α := xs.foldr (insertSorted le) []

private def pairLe (a b : String × String) : Bool := a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2)

/-- Deterministic insertion sort of `(key, value)` pairs. -/
def sortPairs (xs : List (String × String)) : List (String × String) := sortBy pairLe xs

private def encodeField (s : String) : String := s!"{s.utf8ByteSize}:{s};"

private def encodePairs (ps : List (String × String)) : String :=
  String.join (ps.map fun (k, v) => encodeField k ++ encodeField v)

/-- Length-prefixed canonical serialization of a `CacheKeyInput`. -/
def canonicalPayload (inp : CacheKeyInput) : String :=
  let ps := sortPairs inp.launchParams
  let fs := sortPairs (inp.flags.filter fun (k, _) => !nonKeyedFlags.contains k)
  s!"airlean-cache-v{inp.schemaVersion}\nkernel={encodeField inp.kernelName}air={encodeField inp.airSha256}" ++
    s!"params[{ps.length}]={encodePairs ps}flags[{fs.length}]={encodePairs fs}"

/-- Compute the 64-character lowercase SHA-256 hex cache key via `AIRLean.Rec.Sha256`. -/
def cacheKey (inp : CacheKeyInput) : String :=
  AIRLean.Rec.Sha256.hex (AIRLean.Rec.Sha256.hash (canonicalPayload inp).toUTF8)

/-! ## Deterministic LRU Eviction Planner -/

structure CacheEntry where
  key : String
  sizeBytes : Nat
  lastAccessSec : Nat
  pinned : Bool := false
  deriving Repr, DecidableEq, BEq, Inhabited

structure EvictPolicy where
  maxBytes : Nat
  maxAgeDays : Nat := 0
  nowSec : Nat := 0
  deriving Repr, DecidableEq, BEq, Inhabited

structure EvictPlan where
  evict : List CacheEntry
  keep : List CacheEntry
  freedBytes : Nat
  remainingBytes : Nat
  deriving Repr, DecidableEq, BEq, Inhabited

def totalBytes : List CacheEntry → Nat
  | [] => 0
  | e :: rest => e.sizeBytes + totalBytes rest

private def entryLruLe (a b : CacheEntry) : Bool :=
  a.lastAccessSec < b.lastAccessSec || (a.lastAccessSec == b.lastAccessSec && a.key ≤ b.key)

/-- Deterministic LRU sort: oldest `lastAccessSec` first, tie-broken lexicographically by `key`. -/
def sortByLru (xs : List CacheEntry) : List CacheEntry := sortBy entryLruLe xs

def isExpired (policy : EvictPolicy) (e : CacheEntry) : Bool :=
  policy.maxAgeDays > 0 && e.lastAccessSec + policy.maxAgeDays * 86400 < policy.nowSec

/-- Structural LRU trimmer over sorted unpinned entries. -/
def trimLru (pinnedBytes maxBytes : Nat) : List CacheEntry → List CacheEntry × List CacheEntry
  | [] => ([], [])
  | e :: rest =>
    if pinnedBytes + totalBytes (e :: rest) ≤ maxBytes then ([], e :: rest)
    else let (ev, kp) := trimLru pinnedBytes maxBytes rest; (e :: ev, kp)

/-- Plan deterministic LRU + max-age eviction while never deleting any pinned entry. -/
def planEviction (policy : EvictPolicy) (entries : List CacheEntry) : EvictPlan :=
  let pinned := entries.filter (·.pinned)
  let unpinned := sortByLru (entries.filter (!·.pinned))
  let expired := unpinned.filter (isExpired policy)
  let fresh := unpinned.filter (!isExpired policy ·)
  let (trimmed, keptFresh) := trimLru (totalBytes pinned) policy.maxBytes fresh
  let evict := expired ++ trimmed
  let keep := pinned ++ keptFresh
  { evict, keep, freedBytes := totalBytes evict, remainingBytes := totalBytes keep }

/-! ## Proof helpers & Headline Theorems -/

private theorem totalBytes_append (xs ys : List CacheEntry) :
    totalBytes (xs ++ ys) = totalBytes xs + totalBytes ys := by
  induction xs with
  | nil => simp [totalBytes]
  | cons _ _ ih => simp [totalBytes, ih, Nat.add_assoc]

private theorem trimLru_respects_budget (pinnedBytes maxBytes : Nat) (xs : List CacheEntry) :
    pinnedBytes + totalBytes (trimLru pinnedBytes maxBytes xs).2 ≤ max maxBytes pinnedBytes := by
  induction xs with
  | nil => simp [trimLru, totalBytes]; exact Nat.le_max_right ..
  | cons _ _ ih =>
    unfold trimLru; split
    · next hle => exact Nat.le_trans hle (Nat.le_max_left ..)
    · exact ih

private theorem trimLru_evict_subset (pinnedBytes maxBytes : Nat) (xs : List CacheEntry) :
    ∀ e, e ∈ (trimLru pinnedBytes maxBytes xs).1 → e ∈ xs := by
  induction xs with
  | nil => intro e he; simp [trimLru] at he
  | cons _ _ ih =>
    intro e he; unfold trimLru at he; split at he
    · simp at he
    · rcases List.mem_cons.mp he with rfl | hrest
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih e hrest)

private theorem insertSorted_mem {α : Type} (le : α → α → Bool) (x e : α) (xs : List α) :
    e ∈ insertSorted le x xs ↔ e = x ∨ e ∈ xs := by
  induction xs with
  | nil => simp [insertSorted]
  | cons _ _ ih => unfold insertSorted; split <;> simp only [List.mem_cons, ih] <;> grind

private theorem sortBy_mem {α : Type} (le : α → α → Bool) (xs : List α) (e : α) :
    e ∈ sortBy le xs ↔ e ∈ xs := by
  induction xs with
  | nil => simp [sortBy]
  | cons x rest ih =>
    simp only [sortBy, List.foldr_cons]
    exact (insertSorted_mem le x e (sortBy le rest)).trans (by simp [ih])

theorem cacheKey_deterministic (a b : CacheKeyInput) (h : a = b) : cacheKey a = cacheKey b :=
  congrArg cacheKey h

theorem evictPlan_respects_budget (policy : EvictPolicy) (entries : List CacheEntry) :
    (planEviction policy entries).remainingBytes ≤
      max policy.maxBytes (totalBytes (entries.filter (fun e => e.pinned))) := by
  unfold planEviction; dsimp only; rw [totalBytes_append]
  exact trimLru_respects_budget _ policy.maxBytes _

theorem evictPlan_respects_budget_when_pinned_fits (policy : EvictPolicy) (entries : List CacheEntry)
    (hpinned : totalBytes (entries.filter (fun e => e.pinned)) ≤ policy.maxBytes) :
    (planEviction policy entries).remainingBytes ≤ policy.maxBytes :=
  Nat.le_trans (evictPlan_respects_budget policy entries) (by omega)

theorem evictPlan_preserves_pinned (policy : EvictPolicy) (entries : List CacheEntry) :
    (∀ e ∈ (planEviction policy entries).evict, e.pinned = false) ∧
    (∀ e ∈ entries, e.pinned = true → e ∈ (planEviction policy entries).keep) := by
  unfold planEviction; dsimp only
  have hunp : ∀ e ∈ sortByLru (entries.filter (!·.pinned)), e.pinned = false := fun e h => by
    have := (List.mem_filter.mp ((sortBy_mem ..).mp h)).2; simpa using this
  refine ⟨fun e he => ?_, fun e he hp => List.mem_append_left _ (List.mem_filter.mpr ⟨he, hp⟩)⟩
  rcases List.mem_append.mp he with hexp | htrim
  · exact hunp e (List.mem_filter.mp hexp).1
  · exact hunp e (List.mem_filter.mp (trimLru_evict_subset _ _ _ e htrim)).1

end AIRLean.Engine.CacheKey
