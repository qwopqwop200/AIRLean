import AIRLean.Rec.Sha256

/-!
# Pure Lean 4 Deterministic SHA-256 Cache-Key & LRU Eviction Planner

Pure-computation core for `airlean/engine/cache.py`:
- Computes canonical SHA-256 cache keys via `AIRLean.Rec.Sha256` over
  `(schemaVersion, kernelName, airSha256, launchParams, flags)` using length-prefixed
  canonical encoding and deterministic lexicographic sorting.
- Plans deterministic LRU eviction under `maxBytes` and `maxAgeDays` while strictly
  preserving all pinned entries.

All definitions are total (zero `sorry`, zero `partial def`, standard 3 axioms only).
-/

namespace AIRLean.Engine.CacheKey

/-- Frama-C-style cache lifecycle modes matching `airlean.engine.cache.CACHE_MODES`. -/
inductive CacheMode where
  | none
  | update
  | replay
  | rebuild
  | offline
  | cleanup
  deriving Repr, DecidableEq, BEq, Inhabited

def CacheMode.ofString? (s : String) : Option CacheMode :=
  match s.trimAscii.toString.toLower with
  | "" | "update" => some .update
  | "none" => some .none
  | "replay" => some .replay
  | "rebuild" => some .rebuild
  | "offline" => some .offline
  | "cleanup" => some .cleanup
  | _ => Option.none

/-- Canonical cache key input covering schema version, kernel, AIR digest, launch parameters, and flags. -/
structure CacheKeyInput where
  schemaVersion : Nat := 1
  kernelName : String
  airSha256 : String
  launchParams : List (String × String) := []
  flags : List (String × String) := []
  deriving Repr, DecidableEq, BEq, Inhabited

/-- Environment flags that do not affect semantic analysis results (`airlean.engine.cache.NOT_KEYED`). -/
def nonKeyedFlags : List String :=
  [ "AIRLEAN_OUT"
  , "AIRLEAN_CACHE_MAX_GB"
  , "AIRLEAN_CACHE_MODE"
  , "AIRLEAN_SEAL_LOG"
  , "AIRLEAN_CONTENT_STORE"
  ]

private def pairLe (a b : String × String) : Bool :=
  a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2)

/-- Deterministic insertion sort of `(key, value)` pairs. -/
def sortPairs (xs : List (String × String)) : List (String × String) :=
  let rec insert (p : String × String) : List (String × String) → List (String × String)
    | [] => [p]
    | q :: qs => if pairLe p q then p :: q :: qs else q :: insert p qs
  xs.foldr insert []

private def encodeField (s : String) : String :=
  s!"{s.utf8ByteSize}:{s};"

private def encodePairs (ps : List (String × String)) : String :=
  String.join (ps.map fun (k, v) => encodeField k ++ encodeField v)

/-- Length-prefixed canonical serialization of a `CacheKeyInput` (collision-free across field boundaries). -/
def canonicalPayload (inp : CacheKeyInput) : String :=
  let sortedParams := sortPairs inp.launchParams
  let filteredFlags := inp.flags.filter (fun (k, _) => !(nonKeyedFlags.contains k))
  let sortedFlags := sortPairs filteredFlags
  s!"airlean-cache-v{inp.schemaVersion}\n" ++
    "kernel=" ++ encodeField inp.kernelName ++
    "air=" ++ encodeField inp.airSha256 ++
    s!"params[{sortedParams.length}]=" ++ encodePairs sortedParams ++
    s!"flags[{sortedFlags.length}]=" ++ encodePairs sortedFlags

/-- Compute the 64-character lowercase SHA-256 hex cache key via `AIRLean.Rec.Sha256`. -/
def cacheKey (inp : CacheKeyInput) : String :=
  AIRLean.Rec.Sha256.hex (AIRLean.Rec.Sha256.hash (canonicalPayload inp).toUTF8)

/-! ## Deterministic LRU Eviction Planner -/

/-- A cache entry considered by the eviction planner. -/
structure CacheEntry where
  key : String
  sizeBytes : Nat
  lastAccessSec : Nat
  pinned : Bool := false
  deriving Repr, DecidableEq, BEq, Inhabited

/-- Eviction budget and age policy. `maxAgeDays = 0` disables age-based expiry. -/
structure EvictPolicy where
  maxBytes : Nat
  maxAgeDays : Nat := 0
  nowSec : Nat := 0
  deriving Repr, DecidableEq, BEq, Inhabited

/-- Result of planning LRU cache eviction. -/
structure EvictPlan where
  evict : List CacheEntry
  keep : List CacheEntry
  freedBytes : Nat
  remainingBytes : Nat
  deriving Repr, DecidableEq, BEq, Inhabited

/-- Total size in bytes of a list of cache entries. -/
def totalBytes : List CacheEntry → Nat
  | [] => 0
  | e :: rest => e.sizeBytes + totalBytes rest

private def entryLruLe (a b : CacheEntry) : Bool :=
  a.lastAccessSec < b.lastAccessSec ||
    (a.lastAccessSec == b.lastAccessSec && a.key ≤ b.key)

/-- Deterministic LRU sort: oldest `lastAccessSec` first, tie-broken lexicographically by `key`. -/
def sortByLru (xs : List CacheEntry) : List CacheEntry :=
  let rec insert (e : CacheEntry) : List CacheEntry → List CacheEntry
    | [] => [e]
    | y :: ys => if entryLruLe e y then e :: y :: ys else y :: insert e ys
  xs.foldr insert []

/-- True when an entry exceeds `policy.maxAgeDays` relative to `policy.nowSec`. -/
def isExpired (policy : EvictPolicy) (e : CacheEntry) : Bool :=
  policy.maxAgeDays > 0 && e.lastAccessSec + policy.maxAgeDays * 86400 < policy.nowSec

/-- Structural LRU trimmer over already-sorted unpinned entries.
Evicts oldest entries from the front until `pinnedBytes + totalBytes kept ≤ maxBytes`
(or no unpinned entries remain). -/
def trimLru (pinnedBytes maxBytes : Nat) : List CacheEntry → List CacheEntry × List CacheEntry
  | [] => ([], [])
  | e :: rest =>
    if pinnedBytes + totalBytes (e :: rest) ≤ maxBytes then
      ([], e :: rest)
    else
      let (ev, kp) := trimLru pinnedBytes maxBytes rest
      (e :: ev, kp)

/-- Plan deterministic LRU + max-age eviction while never deleting any pinned entry. -/
def planEviction (policy : EvictPolicy) (entries : List CacheEntry) : EvictPlan :=
  let pinned := entries.filter (fun e => e.pinned)
  let unpinnedSorted := sortByLru (entries.filter (fun e => !e.pinned))
  let expired := unpinnedSorted.filter (fun e => isExpired policy e)
  let fresh := unpinnedSorted.filter (fun e => !isExpired policy e)
  let pinnedBytes := totalBytes pinned
  let (trimmed, keptFresh) := trimLru pinnedBytes policy.maxBytes fresh
  let evict := expired ++ trimmed
  let keep := pinned ++ keptFresh
  { evict
  , keep
  , freedBytes := totalBytes evict
  , remainingBytes := totalBytes keep
  }

/-! ## Proof helpers & Headline Theorems -/

private theorem totalBytes_append (xs ys : List CacheEntry) :
    totalBytes (xs ++ ys) = totalBytes xs + totalBytes ys := by
  induction xs with
  | nil => simp [totalBytes]
  | cons x rest ih =>
    simp [totalBytes, ih, Nat.add_assoc]

private theorem trimLru_respects_budget (pinnedBytes maxBytes : Nat) (xs : List CacheEntry) :
    pinnedBytes + totalBytes (trimLru pinnedBytes maxBytes xs).2 ≤ max maxBytes pinnedBytes := by
  induction xs with
  | nil =>
    simp [trimLru, totalBytes]
    exact Nat.le_max_right maxBytes pinnedBytes
  | cons e rest ih =>
    unfold trimLru
    split
    · next hle =>
      exact Nat.le_trans hle (Nat.le_max_left maxBytes pinnedBytes)
    · exact ih

private theorem trimLru_evict_subset (pinnedBytes maxBytes : Nat) (xs : List CacheEntry) :
    ∀ e, e ∈ (trimLru pinnedBytes maxBytes xs).1 → e ∈ xs := by
  induction xs with
  | nil =>
    intro e he
    simp [trimLru] at he
  | cons x rest ih =>
    intro e he
    unfold trimLru at he
    split at he
    · simp at he
    · simp at he
      rcases he with rfl | hrest
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem x (ih e hrest)

private theorem sortByLru_insert_mem (x e : CacheEntry) (xs : List CacheEntry) :
    e ∈ sortByLru.insert x xs ↔ e = x ∨ e ∈ xs := by
  induction xs with
  | nil => simp [sortByLru.insert]
  | cons y ys ih =>
    unfold sortByLru.insert
    split
    · simp
    · simp only [List.mem_cons, ih]
      constructor
      · intro h
        rcases h with rfl | rfl | hmem
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hmem)
      · intro h
        rcases h with rfl | rfl | hmem
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hmem)

private theorem sortByLru_mem (xs : List CacheEntry) (e : CacheEntry) :
    e ∈ sortByLru xs ↔ e ∈ xs := by
  induction xs with
  | nil => simp [sortByLru]
  | cons x rest ih =>
    simp only [sortByLru, List.foldr_cons]
    exact (sortByLru_insert_mem x e (sortByLru rest)).trans (by simp [ih])

/-- **Theorem `cacheKey_deterministic`**: identical `CacheKeyInput` values always produce the exact
same SHA-256 cache key. -/
theorem cacheKey_deterministic (a b : CacheKeyInput) (h : a = b) :
    cacheKey a = cacheKey b := by
  subst h
  rfl

/-- **Theorem `evictPlan_respects_budget`**: the bytes remaining after `planEviction` never exceed
`max policy.maxBytes (totalBytes pinned)` — and whenever pinned entries fit within
`policy.maxBytes`, `remainingBytes ≤ policy.maxBytes`. -/
theorem evictPlan_respects_budget (policy : EvictPolicy) (entries : List CacheEntry) :
    (planEviction policy entries).remainingBytes ≤
      max policy.maxBytes (totalBytes (entries.filter (fun e => e.pinned))) := by
  unfold planEviction
  dsimp only
  rw [totalBytes_append]
  exact trimLru_respects_budget (totalBytes (entries.filter (fun e => e.pinned))) policy.maxBytes _

/-- Corollary: when pinned entries fit within `policy.maxBytes`, remaining bytes are strictly
bounded by `policy.maxBytes`. -/
theorem evictPlan_respects_budget_when_pinned_fits (policy : EvictPolicy) (entries : List CacheEntry)
    (hpinned : totalBytes (entries.filter (fun e => e.pinned)) ≤ policy.maxBytes) :
    (planEviction policy entries).remainingBytes ≤ policy.maxBytes := by
  have h := evictPlan_respects_budget policy entries
  have hmax : max policy.maxBytes (totalBytes (entries.filter (fun e => e.pinned))) = policy.maxBytes :=
    Nat.max_eq_left hpinned
  omega

/-- **Theorem `evictPlan_preserves_pinned`**: no pinned entry is ever placed in `evict`, and every
pinned entry from `entries` is retained in `keep`. -/
theorem evictPlan_preserves_pinned (policy : EvictPolicy) (entries : List CacheEntry) :
    (∀ e ∈ (planEviction policy entries).evict, e.pinned = false) ∧
    (∀ e ∈ entries, e.pinned = true → e ∈ (planEviction policy entries).keep) := by
  constructor
  · intro e he
    unfold planEviction at he
    dsimp only at he
    rw [List.mem_append] at he
    rcases he with hexp | htrim
    · rw [List.mem_filter] at hexp
      have hmem := (sortByLru_mem _ e).mp hexp.1
      rw [List.mem_filter] at hmem
      simpa using hmem.2
    · have hfresh := trimLru_evict_subset _ _ _ e htrim
      rw [List.mem_filter] at hfresh
      have hmem := (sortByLru_mem _ e).mp hfresh.1
      rw [List.mem_filter] at hmem
      simpa using hmem.2
  · intro e he hp
    unfold planEviction
    dsimp only
    rw [List.mem_append]
    left
    rw [List.mem_filter]
    exact ⟨he, hp⟩

end AIRLean.Engine.CacheKey
