import AIRLean.Sem.Group
import Std.Data.HashMap

/-!
# Deciding a race witness

`Check/Replay.lean` replays the witness threadgroups of a race finding under the scheduler
(`Sem/Group.lean`) with its trace on, and hands this module the run as a table of items in the
order the scheduler made them (`Item`): every access (a log row `Group.Row` with the line of
its trace event) and every barrier firing.

**What a race is here.** The model's synchronisation is the threadgroup barrier: in a run with
no fence and no atomic whose order is not relaxed (`orders = 0`, counted by the replay), the
happens-before order `HB` is program order (two accesses of one thread) and barrier order (a
barrier of the threadgroup fired between two of its items), closed under transitivity; relaxed
atomics order nothing (`Check/Relaxed.lean`, `hb_relaxed`). Threadgroups are not ordered with
each other at all (that needs release/acquire atomics or device-scope fences). A race is two
accesses that both happen in the run, touch a common byte, at least one writes, not both are
atomic, and neither happens before the other (`racyB`, `racy_unordered`): MSL's data race,
undefined behaviour. Two accesses of one SIMD group are not taken (the interpreter calls them SUSPECT:
lock-step makes them ordered on Apple GPUs), and two plain writes count only when each is its
thread's last write of the byte in its barrier interval (in its threadgroup's whole run for
writes of different threadgroups) and they store different bytes there: the writers' last
values then disagree, which is the negation of the premise of `BenignRaces.flush_sound`, the
proved rule that makes same-value write/write overlaps benign.

`hb_char` collapses the transitive closure: `HB t i k` holds only when `i < k`, both items are
of one threadgroup, and they are of one thread or a barrier of that threadgroup lies between.
`judge_confirmed`: a confirmation names two items with `racyB`, one of them the claimed access
(the witness thread at the claimed line, in the claimed allocation), and a run with no fences
and relaxed atomics only; by `racy_unordered` neither of the two happens before the other.

The search for the pair (`search`) is not proved: whatever it finds is re-checked by `racyB` and
`wwOK` before it is confirmed.
-/

namespace AIRLean.Check.Race
open AIRLean.Sem.Group (Loc SIMD)

/-- An access of the run: threadgroup, thread (index in the threadgroup), program line, first
byte, size, whether it writes, whether it is atomic, the bytes a plain write stored, and the
allocation it was made through (`loc`'s, unless the replay keys the bytes by their `MTLBuffer`:
`Replay.aliasItem`). -/
structure Acc where
  tg : Nat
  th : Nat
  line : Nat
  loc : Loc
  size : Nat
  write : Bool
  atomic : Bool
  val : ByteArray
  via : Nat
  /-- Synchronization scope for atomic accesses (`0` = thread, `1` = threadgroup, `2+` =
  device/system/unknown; default `2` is conservative). -/
  scope : Nat := 2

/-- Does barrier/fence `mem_flags` cover address space `space`?
`space = 1` (`device`) requires bit 0 (`mem_device = 1`);
`space = 3` (`threadgroup`) requires bit 1 (`mem_threadgroup = 2`);
`space = 4` (texture proxy space) requires bit 2 (`mem_texture = 4`).
`flags = 0` (`mem_none`) covers none of them. -/
def flagsCover (flags space : Nat) : Bool :=
  if space == 1 then flags &&& 1 != 0
  else if space == 3 then flags &&& 2 != 0
  else if space == 4 then flags &&& 4 != 0
  else false

/-- An item of the run, in the scheduler's order: an access, or a barrier of threadgroup `tg`
firing with `mem_flags` `flags`. -/
inductive Item where
  | acc (a : Acc)
  | bar (tg : Nat) (flags : Nat := 3)

instance : Inhabited Item := ⟨.bar 0 3⟩

def Item.tg : Item → Nat
  | .acc a => a.tg
  | .bar g _ => g

def Item.isBarOf (g space : Nat) : Item → Bool
  | .bar g' fl => g' == g && flagsCover fl space
  | .acc _ => false

def Item.isAnyBarOf (g : Nat) : Item → Bool
  | .bar g' _ => g' == g
  | .acc _ => false

/-- Any barrier of threadgroup `g` (regardless of `mem_flags`) fires strictly between `i` and `k`. -/
def hasAnyBarBetween (t : Array Item) (g i k : Nat) : Bool :=
  (List.range' (i + 1) (k - (i + 1))).any fun b => (t[b]?.map (·.isAnyBarOf g)) == some true

/-- Access `a` touches byte `x`. -/
def Acc.covers (a : Acc) (x : Loc) : Bool :=
  a.loc.space == x.space && a.loc.alloc == x.alloc && a.loc.off ≤ x.off && x.off < a.loc.off + a.size

/-! ## Happens-before -/

/-- The model's happens-before on positions of the run `t` for address space `space`: program order,
space-covering barrier order, and their transitive closure. -/
inductive HB (t : Array Item) (space : Nat) : Nat → Nat → Prop
  | po {i k : Nat} {a b : Acc} : i < k → t[i]? = some (.acc a) → t[k]? = some (.acc b) →
      a.tg = b.tg → a.th = b.th → HB t space i k
  | bar {i b k : Nat} {x y : Item} : i < b → b < k → t[i]? = some x → t[k]? = some y →
      x.tg = y.tg → (t[b]?.map (·.isBarOf x.tg space)) = some true → HB t space i k
  | trans {i j k : Nat} : HB t space i j → HB t space j k → HB t space i k

/-- Items `i` and `k` are accesses of one thread. -/
def SameThread (t : Array Item) (i k : Nat) : Prop :=
  ∃ a b, t[i]? = some (.acc a) ∧ t[k]? = some (.acc b) ∧ a.th = b.th

/-- A barrier of threadgroup `g` whose `mem_flags` cover `space` fires strictly between `i` and `k`. -/
def BarBetween (t : Array Item) (g space i k : Nat) : Prop :=
  ∃ b, i < b ∧ b < k ∧ (t[b]?.map (·.isBarOf g space)) = some true

/-- **The closure collapses**: `HB t space i k` means `i < k`, one threadgroup, and one thread or a
space-covering barrier of that threadgroup in between. -/
theorem hb_char {t : Array Item} {space i k : Nat} (h : HB t space i k) :
    i < k ∧ ∃ x y, t[i]? = some x ∧ t[k]? = some y ∧ x.tg = y.tg ∧
      (SameThread t i k ∨ BarBetween t x.tg space i k) := by
  induction h with
  | po hik hi hk htg hth =>
    exact ⟨hik, _, _, hi, hk, htg, .inl ⟨_, _, hi, hk, hth⟩⟩
  | bar hib hbk hi hk htg hb =>
    exact ⟨by omega, _, _, hi, hk, htg, .inr ⟨_, hib, hbk, hb⟩⟩
  | trans _ _ ih1 ih2 =>
    obtain ⟨h1, x, y, hx, hy, hxy, c1⟩ := ih1
    obtain ⟨h2, y', z, hy', hz, hyz, c2⟩ := ih2
    rw [hy] at hy'
    cases hy'
    refine ⟨by omega, x, z, hx, hz, hxy.trans hyz, ?_⟩
    rcases c1 with ⟨a, b, ha, hb, hab⟩ | ⟨b, hb1, hb2, hb⟩
    · rcases c2 with ⟨b', c, hb', hc, hbc⟩ | ⟨b2, hb3, hb4, hb5⟩
      · rw [hb] at hb'
        cases hb'
        exact .inl ⟨a, c, ha, hc, hab.trans hbc⟩
      · exact .inr ⟨b2, by omega, hb4, by rw [hxy]; exact hb5⟩
    · exact .inr ⟨b, hb1, by omega, hb⟩

/-! ## Races -/

/-- No barrier of threadgroup `g` whose `mem_flags` cover `space` fires strictly between `i` and `k`. -/
def noBarB (t : Array Item) (g space i k : Nat) : Bool :=
  (List.range' (i + 1) (k - (i + 1))).all fun b => (t[b]?.map (·.isBarOf g space)) != some true

theorem noBarB_spec {t : Array Item} {g space i k : Nat} (h : noBarB t g space i k = true) :
    ¬ BarBetween t g space i k := by
  rintro ⟨b, hib, hbk, hb⟩
  have := List.all_eq_true.mp h b (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  simp [hb] at this

/-- Two overlapping accesses are exempt from racing as an atomic-vs-atomic pair only when both
are atomic, cover the exact same byte range (`a.loc == b.loc && a.size == b.size`), and both
scopes mutually cover the pair (`≥ 1` within a threadgroup, `≥ 2` across threadgroups). -/
def atomicPairExempt (a b : Acc) : Bool :=
  a.atomic && b.atomic && a.loc == b.loc && a.size == b.size &&
    (if a.tg == b.tg then decide (1 ≤ a.scope) && decide (1 ≤ b.scope)
     else decide (2 ≤ a.scope) && decide (2 ≤ b.scope))

/-- Mixed-size or partially-overlapping atomics are never exempt from racing. -/
theorem atomicPairExempt_false_of_mixed_size {a b : Acc} (h : a.loc ≠ b.loc ∨ a.size ≠ b.size) :
    atomicPairExempt a b = false := by
  unfold atomicPairExempt
  rcases h with hloc | hsz
  · have hne : (a.loc == b.loc) = false := beq_false_of_ne hloc
    simp [hne]
  · have hne : (a.size == b.size) = false := beq_false_of_ne hsz
    simp [hne]

/-- Narrow-scope (`scope < 2`, i.e. thread or threadgroup) atomics across different threadgroups
are never exempt from racing. -/
theorem atomicPairExempt_false_of_narrow_scope_cross_tg {a b : Acc}
    (htg : a.tg ≠ b.tg) (hsc : a.scope < 2 ∨ b.scope < 2) :
    atomicPairExempt a b = false := by
  unfold atomicPairExempt
  have hne : (a.tg == b.tg) = false := beq_false_of_ne htg
  rcases hsc with h | h
  · simp [hne, show ¬ 2 ≤ a.scope by omega]
  · simp [hne, show ¬ 2 ≤ b.scope by omega]

/-- Thread-scope (`scope = 0`) atomics are never exempt from racing with another thread. -/
theorem atomicPairExempt_false_of_thread_scope {a b : Acc} (hsc : a.scope = 0 ∨ b.scope = 0) :
    atomicPairExempt a b = false := by
  unfold atomicPairExempt
  cases (a.tg == b.tg)
  · rcases hsc with h | h
    · simp [show ¬ 2 ≤ a.scope by omega]
    · simp [show ¬ 2 ≤ b.scope by omega]
  · rcases hsc with h | h
    · simp [show ¬ 1 ≤ a.scope by omega]
    · simp [show ¬ 1 ≤ b.scope by omega]

/-- Items `i < k` are a race on byte `x`: two accesses touching `x`, one of them a write, not
exempted by `atomicPairExempt`, of different threadgroups, or of different threads (of different
SIMD groups) of one threadgroup with no `x.space`-covering barrier of it in between. -/
def racyB (t : Array Item) (i k : Nat) (x : Loc) : Bool :=
  match t[i]?, t[k]? with
  | some (.acc a), some (.acc b) =>
    decide (i < k) && a.covers x && b.covers x && (a.write || b.write) && !atomicPairExempt a b &&
      ((a.tg != b.tg && x.space == 1) || (a.tg == b.tg && a.th / SIMD != b.th / SIMD && noBarB t a.tg x.space i k))
  | _, _ => false

/-- Items `i < k` form a same-SIMD-group atomic conflict on byte `x`: distinct threads of the same
SIMD group (`a.tg == b.tg && a.th != b.th && a.th / SIMD == b.th / SIMD`), covering `x`, at least
one writing, at least one atomic (`a.atomic || b.atomic`), not exempted by `atomicPairExempt`
(atomic-vs-plain, mixed-size atomic, or thread-scope atomic), with no `x.space`-covering barrier
in between. Identifiable for `SUSPECT` reporting; never promoted to `CONFIRMED` by `racyB`. -/
def sameSimdAtomicConflict (t : Array Item) (i k : Nat) (x : Loc) : Bool :=
  match t[i]?, t[k]? with
  | some (.acc a), some (.acc b) =>
    decide (i < k) && a.covers x && b.covers x && (a.write || b.write) &&
      (a.atomic || b.atomic) && !atomicPairExempt a b &&
      a.tg == b.tg && a.th != b.th && a.th / SIMD == b.th / SIMD &&
      noBarB t a.tg x.space i k
  | _, _ => false

/-- Same-SIMD atomic conflicts are never promoted to `CONFIRMED` by `racyB`. -/
theorem sameSimdAtomicConflict_not_racyB {t : Array Item} {i k : Nat} {x : Loc}
    (h : sameSimdAtomicConflict t i k x = true) : racyB t i k x = false := by
  unfold sameSimdAtomicConflict at h
  unfold racyB
  split at h
  · rename_i a b hi hk
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, htg⟩, _⟩, hsg⟩, _⟩ := h
    simp [htg, hsg]
  · simp at h

/-- **A race is unordered.** -/
theorem racy_unordered {t : Array Item} {i k : Nat} {x : Loc} (h : racyB t i k x = true) :
    ¬ HB t x.space i k ∧ ¬ HB t x.space k i := by
  unfold racyB at h
  split at h
  · rename_i a b hi hk
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne, ne_eq,
      beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨hik, -⟩, -⟩, -⟩, -⟩, hsep⟩ := h
    refine ⟨fun hb => ?_, fun hb => absurd (hb_char hb).1 (by omega)⟩
    obtain ⟨-, x', y', hx, hy, hxy, c⟩ := hb_char hb
    rw [hi] at hx; cases hx
    rw [hk] at hy; cases hy
    simp only [Item.tg] at hxy
    rcases hsep with ⟨hne, -⟩ | ⟨⟨-, hsg⟩, hnb⟩
    · exact hne hxy
    · rcases c with ⟨a', b', ha', hb', hab⟩ | hbar
      · rw [hi] at ha'; cases ha'
        rw [hk] at hb'; cases hb'
        exact hsg (by rw [hab])
      · exact noBarB_spec hnb hbar
  · simp at h

/-! ## Write/write: the writers' last values -/

/-- No write of byte `x` by the thread of `a` follows from position `j` on, up to the next
barrier of its threadgroup (`interval`) or to the end of the run (`!interval`); `whole`: `t` is
the whole run (else reaching its end says nothing). -/
def lastB (t : Array Item) (a : Acc) (x : Loc) (interval whole : Bool) (j : Nat) : Bool :=
  if h : j < t.size then
    match t[j] with
    | .bar g fl => if interval && g == a.tg && flagsCover fl x.space then true else lastB t a x interval whole (j + 1)
    | .acc b =>
      if b.tg == a.tg && b.th == a.th && b.write && b.covers x then false
      else lastB t a x interval whole (j + 1)
  else whole
termination_by t.size - j

/-- The byte of `x` a write stored. -/
def Acc.byteAt (a : Acc) (x : Loc) : Option UInt8 := a.val[x.off - a.loc.off]?

/-- Two plain writes form a race only when each is its thread's last write of `x` (in the barrier
interval for one threadgroup, in the run for two; `whole`: `t` is the whole run) and they store
different bytes there; and no byte states of poison were stored anywhere (`space ≥ 4`), so the
stored bytes are the values. An atomic write vs plain write is always a race (not benign). -/
def wwOK (t : Array Item) (whole : Bool) (i k : Nat) (x : Loc) : Bool :=
  match t[i]?, t[k]? with
  | some (.acc a), some (.acc b) =>
    if a.write && b.write && !a.atomic && !b.atomic then
      let iv := a.tg == b.tg
      lastB t a x iv whole (i + 1) && lastB t b x iv whole (k + 1) &&
        (match a.byteAt x, b.byteAt x with
         | some u, some v => u != v
         | _, _ => false) &&
        t.all fun | .acc c => decide (c.loc.space < 4) | .bar _ _ => true
    else true
  | _, _ => false

/-! ## The judge -/

/-- The claimed access: the witness thread `th` of threadgroup `tg` at line `line`, through an
allocation `alloc` accepts. -/
structure Claim where
  tg : Nat
  th : Nat
  line : Nat
  alloc : Nat → Bool
  /-- The access of the other thread the finding names (thread, threadgroup, line), preferred
  as the partner. -/
  other : Option (Nat × Nat × Nat) := none

def Claim.at (c : Claim) (a : Acc) : Bool :=
  a.tg == c.tg && a.th == c.th && a.line == c.line && c.alloc a.via && decide (a.loc.space < 4)

/-- Item `i` is the claimed access. -/
def atClaim (t : Array Item) (c : Claim) (i : Nat) : Bool :=
  match t[i]? with
  | some (.acc a) => c.at a
  | _ => false

/-- A race: positions `i < k` and the byte `x`; `mine` is the position of the claimed access
(`i` or `k`). -/
structure Pair where
  i : Nat
  k : Nat
  x : Loc
  mine : Nat

inductive Outcome where
  | confirmed (p : Pair)
  /-- The claimed access does not happen. -/
  | noAccess (why : String)
  /-- No access conflicts with the claimed one unordered (values aside). -/
  | none (why : String)
  /-- Conflicting unordered accesses whose write/write values do not make a race. -/
  | benign (why : String)
  /-- Fences or atomics that are not relaxed in the run: the judge has no happens-before for them. -/
  | unsupported (why : String)

/-- The space-covering barriers of its threadgroup fired before each item (`(devEpoch, tgEpoch)`,
for the search only). -/
def epochs (t : Array Item) : Array (Nat × Nat) := Id.run do
  let mut seen1 : Std.HashMap Nat Nat := {}
  let mut seen3 : Std.HashMap Nat Nat := {}
  let mut out : Array (Nat × Nat) := Array.mkEmpty t.size
  for it in t do
    match it with
    | .bar g fl =>
      if fl &&& 1 != 0 then seen1 := seen1.insert g (seen1.getD g 0 + 1)
      if fl &&& 2 != 0 then seen3 := seen3.insert g (seen3.getD g 0 + 1)
      out := out.push (0, 0)
    | .acc a => out := out.push (seen1.getD a.tg 0, seen3.getD a.tg 0)
  return out

/-- Candidate pairs: the claimed accesses against every access sharing a byte with one, unordered
by the epochs, of another SIMD group in one threadgroup (not proved; `judge` re-checks).
Preferred partners (`Claim.other`) first; at most `cap` of each. Also whether any conflicting
unordered pair exists at all (one SIMD group included); `none` when the claimed access does
not happen. -/
def search (t : Array Item) (c : Claim) (cap : Nat := 64) : Option (Array Pair × Bool) := Id.run do
  let ep := epochs t
  -- the claimed accesses, by byte
  let mut mine : Std.HashMap Loc (Array Nat) := {}
  for h : i in [0:t.size] do
    if let .acc a := t[i] then
      if c.at a then
        for d in [0:min a.size 4096] do
          let x := a.loc.add d
          mine := mine.insert x ((mine.getD x #[]).push i)
  if mine.isEmpty then return none
  let mut pref : Array Pair := #[]
  let mut rest : Array Pair := #[]
  let mut any := false
  for h : k in [0:t.size] do
    if pref.size ≥ cap then break
    if let .acc b := t[k] then
      if b.loc.space ≥ 4 then continue
      for d in [0:min b.size 4096] do
        let x := b.loc.add d
        for i in mine.getD x #[] do
          if i == k then continue
          let some (.acc a) := t[i]? | continue
          let cross := a.tg != b.tg && x.space == 1
          let sameEp :=
            if x.space == 1 then (ep[i]?.getD (0, 0)).1 == (ep[k]?.getD (1, 1)).1
            else if x.space == 3 then (ep[i]?.getD (0, 0)).2 == (ep[k]?.getD (1, 1)).2
            else true
          let inside := a.tg == b.tg && a.th != b.th && sameEp
          let conflict := (a.write || b.write) && !atomicPairExempt a b
          if conflict && (cross || inside) then any := true
          if conflict && (cross || (inside && a.th / SIMD != b.th / SIMD)) then
            let p : Pair := if i < k then ⟨i, k, x, i⟩ else ⟨k, i, x, i⟩
            if c.other == some (b.th, b.tg, b.line) then pref := pref.push p
            else if rest.size < cap then rest := rest.push p
  return some (pref ++ rest, any)

/-- The whole check of a candidate. -/
def checkB (t : Array Item) (whole : Bool) (c : Claim) (p : Pair) : Bool :=
  racyB t p.i p.k p.x && wwOK t whole p.i p.k p.x && (p.mine == p.i || p.mine == p.k) && atClaim t c p.mine

/-- The verdict on run `t` (`orders`: its fences and atomics whose order is not relaxed;
`whole`: `t` is the whole run, not a prefix) for claim `c`. -/
def judge (t : Array Item) (orders : Nat) (whole : Bool) (c : Claim) : Outcome :=
  if orders != 0 then .unsupported "the run has fences or atomics that are not relaxed (the judge models relaxed atomics only)" else
  match search t c with
  | none => .noAccess s!"the witness makes no access at line {c.line} in the claimed allocation"
  | some (cands, any) =>
  match cands.find? (checkB t whole c) with
  | some p => if orders == 0 && checkB t whole c p then .confirmed p else .none "unreachable"
  | none =>
    if any then .benign "the conflicting unordered accesses are of one SIMD group, or writes of the same last bytes (or byte states of poison were stored)"
    else .none s!"no access of another thread conflicts with the access at line {c.line} unordered"

/-- **What a confirmation means.** No fence and no atomic that is not relaxed ran, and the two
items are a race of which one is the claimed access: neither happens before the other in the
model (`Relaxed.judge_relaxed`: nor in the model with relaxed atomics). -/
theorem judge_confirmed {t : Array Item} {orders : Nat} {whole : Bool} {c : Claim} {p : Pair}
    (h : judge t orders whole c = .confirmed p) :
    orders = 0 ∧ racyB t p.i p.k p.x = true ∧ wwOK t whole p.i p.k p.x = true ∧
      (p.mine = p.i ∨ p.mine = p.k) ∧ atClaim t c p.mine = true ∧
      ¬ HB t p.x.space p.i p.k ∧ ¬ HB t p.x.space p.k p.i := by
  unfold judge at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · rename_i q _
        split at h
        · rename_i hc
          cases h
          simp only [checkB, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
          obtain ⟨hs, ⟨⟨⟨hr, hw⟩, hm⟩, ha⟩⟩ := hc
          exact ⟨by simpa using hs, hr, hw, hm, ha, racy_unordered hr⟩
        · cases h
      · split at h <;> cases h

/-- Candidate pair `p` is a cross-threadgroup device-memory pair (`a.tg ≠ b.tg ∧ x.space = 1`). -/
def isCrossTg (t : Array Item) (p : Pair) : Bool :=
  match t[p.i]?, t[p.k]? with
  | some (.acc a), some (.acc b) => a.tg != b.tg && p.x.space == 1
  | _, _ => false

/-- Scoped race verdict on run `t` (`orders`: all fences and non-relaxed atomics; `devOrders`:
device/system/unknown-scope fences and non-relaxed atomics; `whole`: `t` is the whole run).
When `orders == 0`, coincides with `judge`; when `orders > 0` and `devOrders == 0`, threadgroup-scoped
synchronization cannot order distinct threadgroups under any `rf`, so cross-threadgroup device
races (`isCrossTg`) are still soundly confirmed while intra-threadgroup races stay `.unsupported`. -/
def judgeScoped (t : Array Item) (orders devOrders : Nat) (whole : Bool) (c : Claim) : Outcome :=
  if orders == 0 then judge t 0 whole c
  else if devOrders != 0 then
    .unsupported "the run has device-scope fences or atomics that are not relaxed (the judge models relaxed and threadgroup-scoped sync only)"
  else
    match search t c with
    | none => .unsupported "the run has threadgroup-scoped fences or atomics that are not relaxed (no cross-threadgroup race found)"
    | some (cands, _) =>
      match cands.find? (fun p => isCrossTg t p && checkB t whole c p) with
      | some p => if devOrders == 0 && isCrossTg t p && checkB t whole c p then .confirmed p else .none "unreachable"
      | none => .unsupported "the run has threadgroup-scoped fences or atomics that are not relaxed (only cross-threadgroup races are judged beside them)"

/-- **What a scoped confirmation means.** Either no fence/ordered atomic ran (`orders = 0`), or
no device-scope fence/ordered atomic ran (`devOrders = 0`) and the confirmed pair is strictly
cross-threadgroup in device memory (`isCrossTg`). In both cases `racyB`, `wwOK`, `atClaim`, and
`¬ HB` hold. -/
theorem judgeScoped_confirmed {t : Array Item} {orders devOrders : Nat} {whole : Bool} {c : Claim}
    {p : Pair} (h : judgeScoped t orders devOrders whole c = .confirmed p) :
    (orders = 0 ∨ (devOrders = 0 ∧ isCrossTg t p = true)) ∧
      racyB t p.i p.k p.x = true ∧ wwOK t whole p.i p.k p.x = true ∧
      (p.mine = p.i ∨ p.mine = p.k) ∧ atClaim t c p.mine = true ∧
      ¬ HB t p.x.space p.i p.k ∧ ¬ HB t p.x.space p.k p.i := by
  unfold judgeScoped at h
  split at h
  · rename_i ho
    have h0 : orders = 0 := by simpa using ho
    obtain ⟨_, hr, hw, hm, ha, hnik, hnki⟩ := judge_confirmed h
    exact ⟨.inl h0, hr, hw, hm, ha, hnik, hnki⟩
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · rename_i q _
          split at h
          · rename_i hc
            cases h
            simp only [checkB, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
            obtain ⟨⟨hd0, hct⟩, ⟨⟨⟨hr, hw⟩, hm⟩, ha⟩⟩ := hc
            exact ⟨.inr ⟨hd0, hct⟩, hr, hw, hm, ha, racy_unordered hr⟩
          · cases h
        · cases h

/-! ## The run as items -/

open AIRLean.Sem.Group in
/-- The item of access event `e` of the trace and its log row `row`. -/
def item (e : Event) (row : Row) : Item :=
  let atomic := row.kind == .a || row.kind == .l
  let val := if row.kind == .w then row.val else .empty
  .acc { tg := row.tg, th := row.thread, line := e.line, loc := row.loc, size := row.size,
         write := row.kind.mods, atomic, val, via := row.loc.alloc }

open AIRLean.Sem.Group in
/-- The items of one threadgroup's run from its trace and log: every access event of the trace
is the next log row (the scheduler writes both in the same move); a mismatch gives `none`.
`Check/AccessList.lean` proves that for a trace that is not full these are the accesses and
barriers of the run. -/
def items (trace : Array Event) (log : Array Row) : Option (Array Item) := go 0 0 #[]
where
  go (i r : Nat) (out : Array Item) : Option (Array Item) :=
    if h : i < trace.size then
      let e := trace[i]
      if e.kind == .barrier then go (i + 1) r (out.push (.bar e.tg e.flags)) else
      match log[r]? with
      | none => none
      | some row =>
        if e.thread == some row.thread && e.tg == row.tg && e.loc == row.loc then
          go (i + 1) (r + 1) (out.push (item e row))
        else none
    else some out
  termination_by trace.size - i

end AIRLean.Check.Race
