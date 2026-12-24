import AIRLean.Sem.MonitorCore
import AIRLean.Sem.Group

/-!
# Race detection of the stage B finder (`Machine.rec`)

The interpreter's race detector (`tests/sem_ref/machine.py`, "race detection"), for the finder
(`Sem.Finder`): per 4-byte word of a tracked allocation (`Alloc.trk_r`, `trk_w`: device buffers
bound to the kernel, reads only when a binding is writable; threadgroup memory) the records of
the accesses so far, at most `max_records_per_word` (`Rec`, Python's record lists). Each access
is compared with the other threads' records of the word (`access`, `Machine._rec_word`); a
conflicting pair is classified as `Machine._conflict` does (`conflict`): of one threadgroup and
the same barrier interval, by the same SIMD group and not ordered by a collective both lanes took
(`TGState.sg_ordered`), writes of the same bytes (`_same_value`), a test-and-set flag
(`compile._flag_reads`), a write/write pair held until the interval ends (`_defer_ww`,
`flushWW`); of two threadgroups (device memory). Threadgroup-memory records are dropped at
every barrier; device records stay for the whole launch.

The finder turns a race (`Out`) into a finding (`Finder.Run.access`), which also gives a plain
load's value the poison-like shadow of the race (`Machine._race`). A tainted branch whose region
holds a barrier, fence or atomic (`ctlSync`, `CBlock.ctl_sync`) makes the races after it SUSPECT
with the interpreter's note (`TGState.sync_taint`, `Machine.sync_taint`).

**Happens-before** (`HB`, `St.syncAtomic`, `St.syncFence`, `St.barrier`, `St.hbLevel`): the
interpreter's two-level vector clocks of atomics, fences and barriers, so that a pair of device
memory, of one threadgroup or of two, ordered by them is no race (level S) or a SUSPECT one
(level M, `_HB_WEAK`); a read through relaxed atomics of another threadgroup's write marks the
thread (`rf_relaxed`, `race-relaxed-flag`); same-value writes after an atomic returned a value
are not benign (`aread`, `_same_msg`).

**Not mirrored: the run falls back** (`Except.error`) on a test-and-set pattern whose pointers it
cannot compare, a race on a compare-exchange's expected value, and a barrier whose flags are not
constant. `strict_memflags` keeps a threadgroup's records across barriers (`St.barrier`).
-/

namespace AIRLean.Sem.RaceDet
open AIRLean.IR AIRLean.Sem

/-- A thread's witness: threadgroup and thread position. -/
abbrev Wit := Dim3 × Dim3

/-- One recorded access of a word (Python's record `[th, epoch, mep, mask, write, atomic, line,
taint, phase, snap, clk]`): the threadgroup (its run serial) and thread, the barrier interval,
the bytes of the word, the kind, the line, whether the access was tainted (sticky), the SIMD
group's collective phase, the word's bytes after a write. -/
structure Rec where
  tg : Nat
  th : Nat
  wit : Wit
  epoch : Nat
  mask : UInt8
  write : Bool
  atomic : Bool
  line : Nat
  taint : Bool
  phase : Nat
  snap : UInt32
  /-- The barrier interval counted by barriers whose flags cover the space (`TGState.mepoch`),
  and the thread's clock (`Thread.clk`), at the access: for happens-before (`hbLevel`). -/
  mep : Nat := 0
  clk : Nat := 0
  /-- Byte offset, byte size, and synchronization scope (`0` = thread, `1` = threadgroup,
  `2+` = device/system/unknown; default `2` is conservative) of the access. -/
  off : Nat := 0
  size : Nat := 4
  scope : Nat := 2
  deriving Inhabited

/-- Which message (`Machine._conflict`): of one threadgroup or of two, a plain race, writes of
the same bytes, a test-and-set flag; `tgSg` a race within a SIMD group (`_same_sg_msg`). -/
inductive Tmpl where
  | tg | tgSame | tgSg | tgFlag | dev | devSame | devFlag
  /-- A pair ordered only by synchronisation the Metal memory model does not guarantee
  (`_HB_WEAK`), of one threadgroup or of two. -/
  | tgHb | devHb
  /-- `strict_memflags`: separated by a barrier whose flags do not cover the space. -/
  | memflags
  deriving Inhabited, BEq, Repr

def Tmpl.name : Tmpl → String
  | .tg => "tg" | .tgSame => "tg_same" | .tgSg => "tg_sg" | .tgFlag => "tg_flag"
  | .dev => "dev" | .devSame => "dev_same" | .devFlag => "dev_flag"
  | .tgHb => "tg_hb" | .devHb => "dev_hb" | .memflags => "memflags"

/-- What follows the message: a racing read whose value reached no use (`_UNUSED_READ_NOTE`), or
one that did (`report_bad`), a write/write pair whose writers agree on the last value though the
record list was full (`_WW_FULL`) or that is benign (`flush_ww`). -/
inductive Suffix where
  | none | unused | use (what : String) (alloc : Option Nat) (line : Nat) | wwFull | wwBenign
  /-- Writers whose last values agree after an atomic returned a value (`_SAME_AREAD`). -/
  | wwAread
  deriving Inhabited

def Suffix.name : Suffix → String
  | .none => "" | .unused => "unused" | .use .. => "use" | .wwFull => "ww_full"
  | .wwBenign => "ww_benign" | .wwAread => "ww_aread"

/-- A race as `Machine._race` reports it: this access (at `line`, by `wit`) against the recorded
one (`other`, at `rline`), the word, the message. -/
structure Info where
  tmpl : Tmpl
  line : Nat
  wit : Wit
  other : Wit
  write : Bool
  atomic : Bool
  rwrite : Bool
  ratomic : Bool
  rline : Nat
  /-- A tainted branch decided a synchronisation that may order the pair (`_SYNC_TAINT_NOTE`). -/
  syncNote : Bool := false
  /-- Writes of the same bytes after an atomic returned a value (`_SAME_AREAD`: not benign). -/
  aread : Bool := false
  /-- Word record table was full (`maxRecs`): same-value check cannot prove all writers agreed. -/
  full : Bool := false
  /-- One of the threadgroups read through relaxed atomics only (`relaxed_only`). -/
  relaxed : Bool := false
  alloc : Nat
  /-- `w * 4`: the offset of the word. -/
  wordOff : Nat
  suffix : Suffix := .none
  deriving Inhabited

def Info.device (i : Info) : Bool :=
  i.tmpl == .dev || i.tmpl == .devSame || i.tmpl == .devFlag || i.tmpl == .devHb

def Info.benign (i : Info) : Bool :=
  !i.full &&
    (((i.tmpl == .tgSame || i.tmpl == .devSame) && !i.aread) || i.tmpl == .tgFlag ||
      i.tmpl == .devFlag || i.suffix matches .wwBenign)

/-- The rule a race finding rests on (none for a benign write/write pair, as `flush_ww`). -/
def Info.rule (i : Info) : String :=
  if i.suffix matches .wwBenign then "" else if i.relaxed then "race-relaxed-flag"
  else if i.device then "race-device" else "race-threadgroup"

/-- A race to report: what, DEFINITE, and whether it is the conflict of a plain load whose value
may take the race's shadow instead (`_race(..., sh=sh)`). -/
structure Out where
  info : Info
  definite : Bool
  deferrable : Bool := false
  deriving Inhabited

/-- What the interpreter knows of the program and options. -/
structure Cfg where
  maxRecs : Nat := 256
  /-- Test-and-set reads: load line to store line (`compile._flag_reads`). -/
  flags : Std.HashMap Nat Nat := {}
  /-- Load lines of a test-and-set pattern whose pointers this module cannot compare. -/
  unsure : Std.HashSet Nat := {}
  /-- `machine._uses_atomics`: the module may synchronise through atomics or fences. -/
  usesAtomics : Bool := false
  /-- `strict_memflags`: a barrier keeps the threadgroup-memory records, and a pair it separates
  without the space's `mem_flags` is a SUSPECT race. -/
  strict : Bool := false
  /-- Allocations whose reads, writes are recorded (`Alloc.trk_r`, `trk_w`). -/
  trkR : Std.HashSet Nat := {}
  trkW : Std.HashSet Nat := {}
  deriving Inhabited

/-! ## Happens-before through atomics and fences (`Machine.sync_atomic`, `sync_fence`)

Vector clocks at two levels, as the interpreter keeps them: 0 (S, what the Metal memory model
guarantees across threadgroups: release/acquire atomics and fences of device scope with
`mem_device`) and 1 (M, also narrower scopes, LLVM atomics and fences, every threadgroup
barrier). A clock maps a threadgroup (its run serial here, the linear index there) to a
frontier: every access of an earlier barrier interval, and the listed threads' accesses of
that interval up to their clock. -/

/-- Compact per-thread clock map for a barrier frontier (`V30a`): avoids HashMap allocation for
the common 0- and 1-thread frontiers. -/
inductive FrClks where
  | empty
  | one (th clk : Nat)
  | many (m : Std.HashMap Nat Nat)
  deriving Inhabited

def FrClks.get? (c : FrClks) (th : Nat) : Option Nat :=
  match c with
  | .empty => none
  | .one t v => if t == th then some v else none
  | .many m => m.get? th

def FrClks.insertMax (c : FrClks) (th clk : Nat) : FrClks :=
  match c with
  | .empty => .one th clk
  | .one t v =>
    if t == th then .one t (max v clk)
    else .many ((({} : Std.HashMap Nat Nat).insert t v).insert th clk)
  | .many m =>
    if (m.get? th).all (· < clk) then .many (m.insert th clk) else .many m

def FrClks.join (a b : FrClks) : FrClks :=
  match a, b with
  | .empty, y => y
  | x, .empty => x
  | x, .one t v => x.insertMax t v
  | .one t v, .many m => (FrClks.many m).insertMax t v
  | .many m1, .many m2 =>
    .many (m2.fold (fun d t c => if (d.get? t).all (· < c) then d.insert t c else d) m1)

/-- A frontier (`_fr_join`'s pairs): the barrier interval and the threads' clocks in it. -/
structure Fr where
  epoch : Nat
  clks : FrClks := .empty
  deriving Inhabited

/-- Compact vector clock (`V30a`): empty, single-threadgroup fast path, or HashMap. -/
inductive VC where
  | empty
  | single (tg : Nat) (f : Fr)
  | many (m : Std.HashMap Nat Fr)
  deriving Inhabited

instance : EmptyCollection VC := ⟨.empty⟩

def VC.isEmpty : VC → Bool
  | .empty => true
  | .single _ _ => false
  | .many m => m.isEmpty

def VC.get? (vc : VC) (tg : Nat) : Option Fr :=
  match vc with
  | .empty => none
  | .single k f => if k == tg then some f else none
  | .many m => m.get? tg

def VC.singleton (tg epoch th clk : Nat) : VC :=
  .single tg { epoch, clks := .one th clk }

def Fr.join (g f : Fr) : Fr :=
  if g.epoch != f.epoch then (if g.epoch > f.epoch then g else f)
  else { g with clks := g.clks.join f.clks }

/-- `_vc_join`. -/
def vcJoin (a b : VC) : VC :=
  match a, b with
  | .empty, y => y
  | x, .empty => x
  | .single k1 f1, .single k2 f2 =>
    if k1 == k2 then .single k1 (f1.join f2)
    else .many ((({} : Std.HashMap Nat Fr).insert k1 f1).insert k2 f2)
  | .many m, .single k f =>
    if m.isEmpty then .single k f
    else .many (m.insert k (match m.get? k with | some g => g.join f | none => f))
  | .single k f, .many m =>
    if m.isEmpty then .single k f
    else .many (m.insert k (match m.get? k with | some g => f.join g | none => f))
  | .many m1, .many m2 =>
    if m2.isEmpty then .many m1
    else if m1.isEmpty then .many m2
    else .many (m2.fold (fun out k f => out.insert k (match out.get? k with
      | some g => g.join f | none => f)) m1)

/-- `_vc_covers`. -/
def vcCovers (vc : VC) (tg epoch th clk : Nat) : Bool :=
  match vc.get? tg with
  | some f => epoch < f.epoch || (epoch == f.epoch && (f.clks.get? th).any (· ≥ clk))
  | none => false

theorem vcCovers_empty (tg epoch th clk : Nat) :
    vcCovers .empty tg epoch th clk = false := rfl

theorem vcCovers_singleton_iff (tg₁ ep₁ th₁ clk₁ tg₂ ep₂ th₂ clk₂ : Nat) :
    vcCovers (VC.singleton tg₁ ep₁ th₁ clk₁) tg₂ ep₂ th₂ clk₂ = true ↔
      tg₁ = tg₂ ∧ (ep₂ < ep₁ ∨ (ep₂ = ep₁ ∧ th₁ = th₂ ∧ clk₂ ≤ clk₁)) := by
  simp only [vcCovers, VC.singleton, VC.get?, FrClks.get?]
  by_cases htg : tg₁ = tg₂
  · subst htg
    simp only [beq_self_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq,
      Bool.and_eq_true, beq_iff_eq, true_and]
    by_cases hth : th₁ = th₂
    · subst hth; simp [Option.any]
    · simp [hth, Option.any]
  · simp [htg]

theorem vcCovers_singleton_self (tg ep th clk : Nat) :
    vcCovers (VC.singleton tg ep th clk) tg ep th clk = true :=
  (vcCovers_singleton_iff ..).mpr ⟨rfl, Or.inr ⟨rfl, rfl, Nat.le_refl _⟩⟩

/-- Inline word record slot (`V30a`): stores 0, 1, or 2 records inline without heap `Array`
allocation, spilling to `many` only when a word holds 3+ records. -/
inductive WordSlot where
  | empty
  | one (r0 : Rec)
  | two (r0 r1 : Rec)
  | many (rs : Array Rec)
  deriving Inhabited

def WordSlot.size : WordSlot → Nat
  | .empty => 0
  | .one _ => 1
  | .two _ _ => 2
  | .many rs => rs.size

def WordSlot.isEmpty : WordSlot → Bool
  | .empty => true
  | .one _ => false
  | .two _ _ => false
  | .many rs => rs.isEmpty

def WordSlot.toArray : WordSlot → Array Rec
  | .empty => #[]
  | .one r0 => #[r0]
  | .two r0 r1 => #[r0, r1]
  | .many rs => rs

def WordSlot.push : WordSlot → Rec → WordSlot
  | .empty, r => .one r
  | .one r0, r => .two r0 r
  | .two r0 r1, r => .many #[r0, r1, r]
  | .many rs, r => .many (rs.push r)

def WordSlot.set! (s : WordSlot) (i : Nat) (r : Rec) : WordSlot :=
  match s, i with
  | .one _, 0 => .one r
  | .two _ r1, 0 => .two r r1
  | .two r0 _, 1 => .two r0 r
  | .many rs, i => .many (rs.set! i r)
  | s, _ => s

def WordSlot.get! (s : WordSlot) (i : Nat) : Rec :=
  match s, i with
  | .one r0, 0 => r0
  | .two r0 _, 0 => r0
  | .two _ r1, 1 => r1
  | .many rs, i => rs[i]!
  | _, _ => default

def WordSlot.any (s : WordSlot) (p : Rec → Bool) : Bool :=
  match s with
  | .empty => false
  | .one r0 => p r0
  | .two r0 r1 => p r0 || p r1
  | .many rs => rs.any p

def WordSlot.foldl {α : Type} (s : WordSlot) (f : α → Rec → α) (init : α) : α :=
  match s with
  | .empty => init
  | .one r0 => f init r0
  | .two r0 r1 => f (f init r0) r1
  | .many rs => rs.foldl f init

theorem WordSlot.size_eq_toArray (s : WordSlot) : s.size = s.toArray.size := by
  cases s <;> rfl

theorem WordSlot.isEmpty_eq_toArray (s : WordSlot) : s.isEmpty = s.toArray.isEmpty := by
  cases s <;> rfl

theorem WordSlot.toArray_push (s : WordSlot) (r : Rec) : (s.push r).toArray = s.toArray.push r := by
  cases s <;> rfl

theorem WordSlot.any_eq_toArray (s : WordSlot) (p : Rec → Bool) : s.any p = s.toArray.any p := by
  cases s with
  | empty => simp [WordSlot.any, WordSlot.toArray]
  | one r0 => simp [WordSlot.any, WordSlot.toArray]
  | two r0 r1 => simp [WordSlot.any, WordSlot.toArray]
  | many rs => rfl

theorem WordSlot.foldl_eq_toArray {α : Type} (s : WordSlot) (f : α → Rec → α) (init : α) :
    s.foldl f init = s.toArray.foldl f init := by
  cases s with
  | empty => simp [WordSlot.foldl, WordSlot.toArray]
  | one r0 => simp [WordSlot.foldl, WordSlot.toArray]
  | two r0 r1 => simp [WordSlot.foldl, WordSlot.toArray]
  | many rs => rfl

/-- One thread's clocks (`Thread.clk`, `vc`, `pacq`, `fvc`, `rf_relaxed`): per level the clock
it acquired, the clocks relaxed atomics read (acquired by a later fence), the clock its last
release fence published. -/
structure HB where
  clk : Nat := 0
  vc0 : VC := {}
  vc1 : VC := {}
  pacq0 : VC := {}
  pacq1 : VC := {}
  fvc0 : VC := {}
  fvc1 : VC := {}
  /-- Intra-threadgroup clocks (`scope ∈ {1, 2, 3}`): `tg3` covers `mem_threadgroup` (`flags & 2`),
  `tg1` covers `mem_device` (`flags & 1`), `tgW` covers weak intra-threadgroup orderings. Never
  consulted across different threadgroups. -/
  tg3 : VC := {}
  tg1 : VC := {}
  tgW : VC := {}
  tgP3 : VC := {}
  tgP1 : VC := {}
  tgPW : VC := {}
  tgF3 : VC := {}
  tgF1 : VC := {}
  tgFW : VC := {}
  deriving Inhabited

/-- `(memory order, scope, mem_flags, from LLVM IR)` of an atomic or a fence. -/
abbrev Sem := Nat × Nat × Nat × Bool

/-- `RELAXED`: the coherent loads and stores. -/
def relaxed : Sem := (0, 2, 0, false)

def isAcq (o : Nat) : Bool := o == 2 || o == 4 || o == 5
def isRel (o : Nat) : Bool := o == 3 || o == 4 || o == 5

/-- What an atomic does (`atomic_access`'s `kind`). -/
inductive AKind where
  | load | store | rmw
  deriving BEq

/-- Write/write races of one word held until the interval ends (`TGState.pending_ww`): per line,
the first (a DEFINITE one replaces a SUSPECT one). -/
structure WW where
  key : UInt64
  epoch : Nat
  lines : Array (Info × Bool) := #[]
  deriving Inhabited

/-- The detector's state: the records of device words (kept across threadgroups) and of
threadgroup-memory words (of this barrier interval), and of the threadgroup that runs: its run
serial, barrier interval, the collective phase of each SIMD group and the lanes of its
collectives in this interval (`TGState.sg_phase`, `sg_fired`), the threadgroup-memory words two
threads accessed in one interval, one writing (`TGState.raced`), pending write/write races. -/
structure St where
  dev : Std.HashMap UInt64 WordSlot := {}
  tgm : Std.HashMap UInt64 WordSlot := {}
  tg : Nat := 0
  epoch : Nat := 0
  phase : Array Nat := #[]
  fired : Array (Array (Nat × UInt32)) := #[]
  raced : Std.HashSet UInt64 := {}
  ww : Array WW := #[]
  wwAt : Std.HashMap UInt64 Nat := {}
  /-- A tainted branch whose region holds a barrier, fence or atomic ran in this interval (a
  superset of `TGState.sync_taint`), or in the launch in a module with atomics
  (`Machine.sync_taint`). -/
  syncTaintTg : Bool := false
  syncTaintDev : Bool := false
  /-- The clocks of the threadgroup's threads, by index. -/
  hb : Array HB := #[]
  /-- The barrier intervals counted by barriers with `mem_device`, `mem_threadgroup`
  (`TGState.mepoch`). -/
  mep1 : Nat := 0
  mep3 : Nat := 0
  /-- The clocks published at each location (`Machine.sync`): by threadgroup (`tg + 1`; 0 for
  device memory), allocation and offset; the last writer's threadgroup. -/
  sync : Std.HashMap (Nat × Nat × Nat) (VC × VC × Option Nat) := {}
  /-- Intra-threadgroup clocks published at each location (keyed by `(tg, alloc, off)` so they
  never cross threadgroups): `(tg3, tg1, tgW)`. -/
  syncTg : Std.HashMap (Nat × Nat × Nat) (VC × VC × VC) := {}
  /-- The threads that read a value another threadgroup wrote through relaxed atomics
  (`Thread.rf_relaxed`): threadgroup and thread. -/
  rf : Std.HashSet (Nat × Nat) := {}
  /-- An atomic returned a value from shared memory (`Machine.aread`). -/
  aread : Bool := false
  deriving Inhabited

def key (alloc w : Nat) : UInt64 := (alloc.toUInt64 <<< 40) ||| w.toUInt64

def byte (x : UInt32) (i : Nat) : UInt32 := (x >>> (8 * i).toUInt32) &&& 0xFF

def bit (m : UInt8) (i : Nat) : Bool := (m >>> i.toUInt8) &&& 1 == 1

/-- A new threadgroup of `n` threads, run serial `tg` (`TGState`, fresh threadgroup memory). -/
def St.start (S : St) (tg n : Nat) : St :=
  let nsg := (n + 31) / 32 + 1
  { S with tgm := {}, tg, epoch := 0, phase := Array.replicate nsg 0,
           fired := Array.replicate nsg #[], raced := {}, ww := #[], wwAt := {},
           syncTaintTg := false, hb := Array.replicate n {}, syncTg := {}, mep1 := 0, mep3 := 0 }

/-- A collective of lanes `lanes` (a bit per lane) of SIMD group `sg` fired
(`TGState.next_phase`): one entry per run of equal lane sets, the oldest dropped past 1024.
Only memory-barrier collectives (`isMemBar = true`, e.g. `air.simdgroup.barrier`) record
participating lanes in `fired` so that `sgOrdered` / `conflict` only suppresses same-SIMD races
across memory barriers, never across execution-only value collectives (`simd_sum`, `simd_shuffle`,
`quad_*`). When `isMemBar = false`, `phase` still advances and a `0` lane mask is recorded so
earlier runs cannot bleed across the phase. -/
def St.collective (S : St) (sg : Nat) (lanes : UInt32) (isMemBar : Bool := true) : St :=
  let effLanes : UInt32 := if isMemBar then lanes else 0
  let ph := S.phase.getD sg 0 + 1
  let runs := S.fired.getD sg #[]
  let runs := if runs.back?.any (·.2 == effLanes) then runs else
    let runs := runs.push (ph, effLanes)
    if runs.size > 1024 then runs.extract 512 runs.size else runs
  { S with phase := S.phase.setIfInBounds sg ph, fired := S.fired.setIfInBounds sg runs }

/-- A barrier with flags `flags` (the first waiting thread's) fired: the next interval (after
`flushWW`). Clears threadgroup-memory records (`tgm`) only when `!strict` AND `all &&& 2 != 0`
(`mem_threadgroup` covers address space 3). With atomics in the module (`hasSync`), the waiting
threads `ths` join their clocks: both levels when every one's flags (`all`) have `mem_device`,
else level 1 (`barrier_sync`). -/
def St.barrier (S : St) (flags : Nat) (hasSync : Bool) (ths : List Nat) (all : Nat)
    (strict : Bool := false) : St :=
  let S := { S with epoch := S.epoch + 1, syncTaintTg := false,
                    tgm := if strict || all &&& 2 == 0 then S.tgm else {},
                    fired := S.fired.map fun _ => #[],
                    mep1 := S.mep1 + (if all &&& 1 != 0 then 1 else 0),
                    mep3 := S.mep3 + (if all &&& 2 != 0 then 1 else 0) }
  if !hasSync then S else
  let get (j : Nat) (lv : Nat) : VC := let h := S.hb.getD j {}; if lv == 0 then h.vc0 else h.vc1
  let lvs := if all &&& 1 != 0 then [0, 1] else [1]
  lvs.foldl (fun S lv =>
    let J := ths.foldl (fun J j => let v := get j lv; if v.isEmpty then J else vcJoin J v) {}
    if J.isEmpty then S
    else { S with hb := ths.foldl (fun hb j =>
      hb.modify j fun h => if lv == 0 then { h with vc0 := J } else { h with vc1 := J }) S.hb }) S

/-- `Machine._own_clock`: thread `th`'s accesses so far at level `lv`
(`0`: `mep1`, `1`: `epoch`, `3`: `mep3`). -/
def St.own (S : St) (th lv : Nat) : VC :=
  let h := S.hb.getD th {}
  let ep := if lv == 0 then S.mep1 else if lv == 3 then S.mep3 else S.epoch
  VC.singleton S.tg ep th h.clk

/-- `Machine.sync_atomic` of thread `th`'s atomic of kind `k` with `sem` at location `key`. -/
def St.syncAtomic (S : St) (th : Nat) (key : Nat × Nat × Nat) (k : AKind) (sem : Sem) : St :=
  let (order, scope, flags, llvm) := sem
  let devScope := (scope == 2 || scope == 3) && !llvm
  let strong := devScope && flags &&& 1 != 0
  let tgScope := scope == 1 || scope == 2 || scope == 3
  let tgAir := tgScope && !llvm
  let tgStrong3 := tgAir && flags &&& 2 != 0
  let tgStrong1 := tgAir && flags &&& 1 != 0
  let tgKey := (S.tg, key.2.1, key.2.2)
  let ent? := S.sync.get? key
  let tgEnt? := S.syncTg.get? tgKey
  let acq := isAcq order
  let S := if k != .store then
      let rf := match ent? with
        | some (_, _, last) => if !acq && last.any (· != S.tg) then S.rf.insert (S.tg, th) else S.rf
        | none => S.rf
      { S with aread := true, rf }
    else S
  let h := Id.run do
    let mut h := S.hb.getD th {}
    if k != .store then
      if let some (l0, l1, _) := ent? then
        if !l0.isEmpty then
          if acq && strong then h := { h with vc0 := vcJoin h.vc0 l0 }
          else if devScope then h := { h with pacq0 := vcJoin h.pacq0 l0 }
        if !l1.isEmpty then
          if acq then h := { h with vc1 := vcJoin h.vc1 l1 }
          else h := { h with pacq1 := vcJoin h.pacq1 l1 }
      if let some (lt3, lt1, ltw) := tgEnt? then
        if !lt3.isEmpty then
          if acq && tgStrong3 then h := { h with tg3 := vcJoin h.tg3 lt3 }
          else if tgAir then h := { h with tgP3 := vcJoin h.tgP3 lt3 }
        if !lt1.isEmpty then
          if acq && tgStrong1 then h := { h with tg1 := vcJoin h.tg1 lt1 }
          else if tgAir then h := { h with tgP1 := vcJoin h.tgP1 lt1 }
        if !ltw.isEmpty then
          if acq && (tgScope || llvm) then h := { h with tgW := vcJoin h.tgW ltw }
          else if tgScope || llvm then h := { h with tgPW := vcJoin h.tgPW ltw }
    return h
  if k == .load then { S with hb := S.hb.setIfInBounds th h }
  else
  let (e0, e1, _) := ent?.getD ({}, {}, none)
  let (et3, et1, etw) := tgEnt?.getD ({}, {}, {})
  let rel := isRel order
  let S' := { S with hb := S.hb.setIfInBounds th h }
  let r0 := if rel && strong then vcJoin h.vc0 (S'.own th 0) else if devScope then h.fvc0 else {}
  let r1 := if rel then vcJoin h.vc1 (S'.own th 1) else h.fvc1
  let rt3 := if rel && tgStrong3 then vcJoin h.tg3 (S'.own th 3) else if tgAir then h.tgF3 else {}
  let rt1 := if rel && tgStrong1 then vcJoin h.tg1 (S'.own th 0) else if tgAir then h.tgF1 else {}
  let rtw := if rel && (tgScope || llvm) then vcJoin h.tgW (S'.own th 1) else if tgScope || llvm then h.tgFW else {}
  let (e0, e1) := if k == .store then (r0, r1)
    else (if r0.isEmpty then e0 else vcJoin e0 r0, if r1.isEmpty then e1 else vcJoin e1 r1)
  let (et3, et1, etw) := if k == .store then (rt3, rt1, rtw)
    else (if rt3.isEmpty then et3 else vcJoin et3 rt3,
          if rt1.isEmpty then et1 else vcJoin et1 rt1,
          if rtw.isEmpty then etw else vcJoin etw rtw)
  let h := if rel then { h with clk := h.clk + 1 } else h
  { S with sync := S.sync.insert key (e0, e1, some S.tg),
           syncTg := S.syncTg.insert tgKey (et3, et1, etw),
           hb := S.hb.setIfInBounds th h }

/-- `Machine.sync_fence` of thread `th`. -/
def St.syncFence (S : St) (th : Nat) (sem : Sem) : St :=
  let (order, scope, flags, llvm) := sem
  let strong := (scope == 2 || scope == 3) && flags &&& 1 != 0 && !llvm
  let tgScope := scope == 1 || scope == 2 || scope == 3
  let tgStrong3 := tgScope && flags &&& 2 != 0 && !llvm
  let tgStrong1 := tgScope && flags &&& 1 != 0 && !llvm
  let acq := isAcq order
  let rel := isRel order
  let h := S.hb.getD th {}
  -- Intra-threadgroup clocks are updated for threadgroup, device, and system scope fences.
  let h := if tgStrong3 then
      let h := if acq && !h.tgP3.isEmpty then { h with tg3 := vcJoin h.tg3 h.tgP3 } else h
      if rel then { h with tgF3 := vcJoin h.tg3 (S.own th 3) } else h
    else h
  let h := if tgStrong1 then
      let h := if acq && !h.tgP1.isEmpty then { h with tg1 := vcJoin h.tg1 h.tgP1 } else h
      if rel then { h with tgF1 := vcJoin h.tg1 (S.own th 0) } else h
    else h
  let h := if tgScope || llvm then
      let h := if acq && !h.tgPW.isEmpty then { h with tgW := vcJoin h.tgW h.tgPW } else h
      if rel then { h with tgFW := vcJoin h.tgW (S.own th 1) } else h
    else h
  -- Cross-threadgroup clocks (`vc0`/`vc1`) are updated only by device/system-scope or LLVM fences
  -- (`scope == 2 || scope == 3 || llvm`), never by thread-scope (`scope == 0`) or threadgroup-scope (`scope == 1`).
  let h := if !(scope == 2 || scope == 3 || llvm) then h else
    let h := if strong then
        let h := if acq && !h.pacq0.isEmpty then { h with vc0 := vcJoin h.vc0 h.pacq0 } else h
        if rel then { h with fvc0 := vcJoin h.vc0 (S.own th 0) } else h
      else h
    let h := if acq && !h.pacq1.isEmpty then { h with vc1 := vcJoin h.vc1 h.pacq1 } else h
    if rel then { h with fvc1 := vcJoin h.vc1 (S.own th 1) } else h
  let h := if rel && (tgScope || llvm) then { h with clk := h.clk + 1 } else h
  { S with hb := S.hb.setIfInBounds th h }

/-- `Machine.hb_level`: 0 when the recorded access `r` happens before thread `th`'s access at
level S, 1 when only at level M, none when unordered. -/
def St.hbLevel (S : St) (space : Nat) (r : Rec) (th : Nat) : Option Nat :=
  let h := S.hb.getD th {}
  if r.tg == S.tg then
    if space == 3 then
      if vcCovers h.tg3 r.tg r.mep r.th r.clk then some 0
      else if vcCovers h.tgW r.tg r.epoch r.th r.clk || vcCovers h.vc1 r.tg r.epoch r.th r.clk then some 1
      else none
    else if space == 1 then
      if vcCovers h.vc0 r.tg r.mep r.th r.clk || vcCovers h.tg1 r.tg r.mep r.th r.clk then some 0
      else if vcCovers h.vc1 r.tg r.epoch r.th r.clk || vcCovers h.tgW r.tg r.epoch r.th r.clk then some 1
      else none
    else none
  else
    if vcCovers h.vc0 r.tg r.mep r.th r.clk then some 0
    else if vcCovers h.vc1 r.tg r.epoch r.th r.clk then some 1
    else none

/-- `TGState.sg_ordered`: did a collective after phase `p`, up to phase `q`, of the SIMD group
include lanes `a` and `b`? -/
def sgOrdered (runs : Array (Nat × UInt32)) (cur p q a b : Nat) : Bool := Id.run do
  let mut e := cur
  for i in [0:runs.size] do
    let (start, lanes) := runs[runs.size - 1 - i]!
    if e ≤ p then return false
    if start ≤ q && (lanes >>> a.toUInt32) &&& 1 == 1 && (lanes >>> b.toUInt32) &&& 1 == 1 then
      return true
    e := start - 1
  return false

/-- Did two threads access a word of these bytes of threadgroup memory in one interval, one of
them writing (`Machine.finalize_uninit`)? -/
def St.hit (S : St) (alloc off n : Nat) : Bool :=
  if n == 0 then false
  else (List.range ((off + n - 1) / 4 + 1 - off / 4)).any fun i => S.raced.contains (key alloc (off / 4 + i))

/-- The access being recorded. -/
structure Access where
  th : Nat
  wit : Wit
  write : Bool
  atomic : Bool
  line : Nat
  taint : Bool
  /-- A plain load (its value may take the race's shadow). -/
  plain : Bool
  /-- Through a view (`Rec.Views`): the view and where it starts in the allocation; a race names
  the view, at the word's offset there (`Machine._race`: `w * 4 - a.sbase`). -/
  view : Option (Nat × Nat) := none
  /-- Byte offset, byte size, and synchronization scope (`0` = thread, `1` = threadgroup,
  `2+` = device/system/unknown; default `2` is conservative) of the access. -/
  off : Nat := 0
  size : Nat := 4
  scope : Nat := 2

/-- Two plain writes of identical bytes (`_same_value`). -/
def sameValue (r : Rec) (mask : UInt8) (a : Access) (snap : UInt32) : Bool :=
  a.write && r.write && !a.atomic && !r.atomic &&
    let m := r.mask &&& mask
    let d := snap ^^^ r.snap
    (m &&& 1 == 0 || d &&& (0xFF : UInt32) == 0) &&
    (m &&& 2 == 0 || d &&& (0xFF00 : UInt32) == 0) &&
    (m &&& 4 == 0 || d &&& (0xFF0000 : UInt32) == 0) &&
    (m &&& 8 == 0 || d &&& (0xFF000000 : UInt32) == 0)

/-- The read of a test-and-set against its store, either order (`Machine._flag_set`); `none`
when this module cannot tell. -/
def flagSet (C : Cfg) (r : Rec) (a : Access) : Option Bool :=
  if !a.write && !a.atomic then
    if C.unsure.contains a.line then none else some (C.flags.get? a.line == some r.line && r.write)
  else if C.unsure.contains r.line then none
  else some (a.write && !r.write && !r.atomic && C.flags.get? r.line == some a.line)

/-- `Machine._defer_ww`: hold a write/write race of word `k` until the interval ends. -/
def St.deferWW (S : St) (k : UInt64) (info : Info) (definite : Bool) : St :=
  let (S, i) := match S.wwAt.get? k with
    | some i => (S, i)
    | none => ({ S with ww := S.ww.push { key := k, epoch := S.epoch }, wwAt := S.wwAt.insert k S.ww.size },
                S.ww.size)
  let p := S.ww[i]!
  match p.lines.findIdx? (·.1.line == info.line) with
  | some j =>
    if p.lines[j]!.2 || !definite then S
    else { S with ww := S.ww.set! i { p with lines := p.lines.set! j (info, definite) } }
  | none => { S with ww := S.ww.set! i { p with lines := p.lines.push (info, definite) } }

/-- `Machine._conflict` of access `a` (bytes `mask` of word `w` of allocation `alloc` in address
space `space`; `snap`: the word after a write) with the recorded access `r` of another thread. -/
def conflict (C : Cfg) (S : St) (space alloc w : Nat) (r : Rec) (a : Access) (mask : UInt8)
    (snap : UInt32) (full : Bool := false) : Except String (St × Option Out) := do
  let tierT := a.taint || r.taint
  let k := key alloc w
  let info (t : Tmpl) : Info :=
    { tmpl := t, line := a.line, wit := a.wit, other := r.wit, write := a.write, atomic := a.atomic,
      rwrite := r.write, ratomic := r.atomic, rline := r.line,
      alloc := (a.view.map (·.1)).getD alloc, wordOff := w * 4 - (a.view.map (·.2)).getD 0 }
  -- a pair ordered by atomics or fences (`hb_level`): nothing at level S, SUSPECT at level M
  -- (`_hb_maybe`)
  let hb := if C.usesAtomics then S.hbLevel space r a.th else none
  if r.tg == S.tg then
    let S := if space == 3 && r.epoch == S.epoch then { S with raced := S.raced.insert k } else S
    if r.epoch != S.epoch then
      -- `strict_memflags`: a barrier whose flags do not cover the space, unless strong atomic/fence
      -- happens-before (`hb == some 0`) already orders the two accesses.
      let mep := if space == 3 then S.mep3 else if space == 1 then S.mep1 else 0
      if C.strict && r.mep == mep && hb != some 0 then
        return (S, some { info := info .memflags, definite := false })
      return (S, none)
    let ww := a.write && r.write && !a.atomic && !r.atomic
    match hb with
    | some 0 => return (S, none)
    | some _ =>
      if ww then return (S.deferWW k { info .tgHb with write := true, atomic := false } false, none)
      return (S, some { info := info .tgHb, definite := false })
    | none => pure ()
    if sameValue r mask a snap then
      return (S, some { info := { info .tgSame with aread := S.aread, full }, definite := false })
    if r.th / 32 == a.th / 32 then
      let ph := S.phase.getD (a.th / 32) 0
      if r.phase != ph &&
          sgOrdered (S.fired.getD (a.th / 32) #[]) ph r.phase ph (r.th % 32) (a.th % 32) then
        return (S, none)
      if ww then return (S.deferWW k { info .tgSg with write := true, atomic := false } false, none)
      return (S, some { info := info .tgSg, definite := false })
    match flagSet C r a with
    | none => throw s!"a test-and-set at line {a.line} this module cannot compare"
    | some true => return (S, some { info := info .tgFlag, definite := false })
    | some false => pure ()
    let note := S.syncTaintTg && !tierT
    let i := { info .tg with syncNote := note }
    if ww then return (S.deferWW k { i with write := true, atomic := false } !(tierT || note), none)
    return (S, some { info := i, definite := !(tierT || note), deferrable := a.plain })
  else
    match hb with
    | some 0 => return (S, none)
    | some _ => return (S, some { info := info .devHb, definite := false })
    | none => pure ()
    if sameValue r mask a snap then
      return (S, some { info := { info .devSame with aread := S.aread, full }, definite := false })
    match flagSet C r a with
    | none => throw s!"a test-and-set at line {a.line} this module cannot compare"
    | some true => return (S, some { info := info .devFlag, definite := false })
    | some false => pure ()
    let note := S.syncTaintDev && !tierT
    let relaxed := S.rf.contains (S.tg, a.th) || S.rf.contains (r.tg, r.th)
    return (S, some { info := { info .dev with syncNote := note, relaxed },
                      definite := !(tierT || note), deferrable := a.plain })

/-- Two overlapping atomic accesses are exempt from racing only when they cover the exact
same byte range (`aOff == rOff && aSize == rSize`) and both scopes mutually cover the pair
(`≥ 1` within a threadgroup, `≥ 2` across threadgroups). -/
def atomicExempt (aScope aOff aSize rScope rOff rSize : Nat) (sameTg : Bool) : Bool :=
  aOff == rOff && aSize == rSize &&
    (if sameTg then decide (1 ≤ aScope) && decide (1 ≤ rScope)
     else decide (2 ≤ aScope) && decide (2 ≤ rScope))

/-- One comparison step of `recWord` against recorded access `r` at slot index `i`. -/
def recStep (C : Cfg) (space alloc w : Nat) (mask : UInt8) (a : Access) (snap : UInt32)
    (full : Bool) (S : St) (outs : Array Out) (mine : Option Nat) (i : Nat) (r : Rec) :
    Except String (St × Array Out × Option Nat) := do
  if r.tg == S.tg && r.th == a.th then
    return (S, outs, if r.write == a.write && r.atomic == a.atomic &&
        (!a.atomic || (r.off == a.off && r.size == a.size && r.scope == a.scope)) then some i else mine)
  if r.mask &&& mask == 0 || !(a.write || r.write) ||
      (a.atomic && r.atomic && atomicExempt a.scope a.off a.size r.scope r.off r.size (r.tg == S.tg)) then
    return (S, outs, mine)
  let (S', o) ← conflict C S space alloc w r a mask snap full
  return (S', match o with | some o => outs.push o | none => outs, mine)

/-- Loop over `.many rs` in `recWord`, total by `rs.size - i`. -/
def recWordMany (C : Cfg) (space alloc w : Nat) (mask : UInt8) (a : Access) (snap : UInt32)
    (full : Bool) (rs : Array Rec) (i : Nat) (S : St) (outs : Array Out) (mine : Option Nat) :
    Except String (St × Array Out × Option Nat) :=
  if h : i < rs.size then do
    let (S', outs', mine') ← recStep C space alloc w mask a snap full S outs mine i rs[i]
    recWordMany C space alloc w mask a snap full rs (i + 1) S' outs' mine'
  else pure (S, outs, mine)
termination_by rs.size - i

/-- `Machine._rec_word`: compare with the other threads' records of the word, then update this
thread's record of the same kind or add one (`WordSlot` inline fast path). -/
def recWord (C : Cfg) (S : St) (space alloc w : Nat) (ent : WordSlot) (mask : UInt8)
    (a : Access) (snap : UInt32) (outs : Array Out) : Except String (St × WordSlot × Array Out) := do
  let ph := S.phase.getD (a.th / 32) 0
  let mep := if space == 3 then S.mep3 else if space == 1 then S.mep1 else 0
  let clk := match S.hb[a.th]? with | some h => h.clk | none => 0
  let fresh : Rec := { tg := S.tg, th := a.th, wit := a.wit, epoch := S.epoch, mask, write := a.write,
                       atomic := a.atomic, line := a.line, taint := a.taint, phase := ph, snap, mep,
                       clk, off := a.off, size := a.size, scope := a.scope }
  match ent with
  | .empty => return (S, .one fresh, outs)
  | _ =>
    let full := ent.size ≥ C.maxRecs
    let (S, outs, mine) ← match ent with
      | .empty => pure (S, outs, none)
      | .one r0 => recStep C space alloc w mask a snap full S outs none 0 r0
      | .two r0 r1 => do
        let (S, outs, mine) ← recStep C space alloc w mask a snap full S outs none 0 r0
        recStep C space alloc w mask a snap full S outs mine 1 r1
      | .many rs => recWordMany C space alloc w mask a snap full rs 0 S outs none
    let ent := match mine with
      | some i =>
        let m := ent.get! i
        let old := m.mask &&& ~~~mask
        if old == 0 || (m.epoch == S.epoch && m.clk == clk && m.phase == ph) then
          let (mask', snap') := if m.epoch == S.epoch then
              -- this thread's own last value of the bytes it wrote before (`flush_ww`)
              let snap' := if a.write && old != 0 then
                  (if old &&& 1 != 0 then m.snap &&& 0xFF else snap &&& 0xFF) |||
                  (if old &&& 2 != 0 then m.snap &&& 0xFF00 else snap &&& 0xFF00) |||
                  (if old &&& 4 != 0 then m.snap &&& 0xFF0000 else snap &&& 0xFF0000) |||
                  (if old &&& 8 != 0 then m.snap &&& 0xFF000000 else snap &&& 0xFF000000)
                else snap
              (m.mask ||| mask, snap')
            else (mask, snap)
          ent.set! i { m with epoch := S.epoch, mask := mask', line := a.line, taint := a.taint || m.taint,
                              phase := ph, snap := snap', mep, clk }
        else if ent.size < C.maxRecs then ent.push fresh else ent
      | none => if ent.size < C.maxRecs || ent.isEmpty then ent.push fresh else ent
    return (S, ent, outs)

/-- Loop over word indices `[w, hiW)` in `access`, total by `hiW - w`. -/
def accessLoop (C : Cfg) (a : Access) (space alloc off n : Nat) (snapOf : Nat → UInt32)
    (w hiW : Nat) (tbl : Std.HashMap UInt64 WordSlot) (S : St) (outs : Array Out) :
    Except String (Std.HashMap UInt64 WordSlot × St × Array Out) :=
  if w < hiW then do
    let lo := max off (w * 4)
    let hi := min (off + n) (w * 4 + 4)
    let mask : UInt8 := ((1 <<< (hi - lo).toUInt8) - 1) <<< (lo - w * 4).toUInt8
    let k := key alloc w
    let snap := if a.write then snapOf w else 0
    let ent := (tbl.get? k).getD .empty
    let tbl := tbl.erase k
    let (S', ent, outs') ← recWord C S space alloc w ent mask a snap outs
    accessLoop C a space alloc off n snapOf (w + 1) hiW (tbl.insert k ent) S' outs'
  else pure (tbl, S, outs)
termination_by hiW - w

/-- `Machine.rec`: record an access of `n` bytes at `off` of allocation `alloc` in address space
`space` (`snapOf w`: word `w` after the access), with the races it makes. -/
def access (C : Cfg) (S : St) (a : Access) (space alloc off n : Nat) (snapOf : Nat → UInt32) :
    Except String (St × Array Out) :=
  if n == 0 then pure (S, #[])
  else do
    let isTg := space == 3
    let tbl := if isTg then S.tgm else S.dev
    let S := if isTg then { S with tgm := {} } else { S with dev := {} }
    let (tbl, S, outs) ← accessLoop C a space alloc off n snapOf (off / 4) ((off + n - 1) / 4 + 1) tbl S #[]
    return (if isTg then { S with tgm := tbl } else { S with dev := tbl }, outs)

/-- `Machine.flush_ww`: the write/write races of the interval that ends. Benign when the writers'
last values agree byte by byte (`BenignRaces.flush_sound`). -/
def St.flushWW (C : Cfg) (S : St) : Except String (St × Array Out) := do
  let mut outs := #[]
  for p in S.ww do
    let ent := ((S.tgm.get? p.key <|> S.dev.get? p.key)).getD .empty
    let (_, n, same) := ent.foldl (init := (#[none, none, none, none], 0, true)) fun (last, n, same) r =>
      if r.write && !r.atomic && r.epoch == p.epoch && r.tg == S.tg then Id.run do
        let mut last : Array (Option UInt32) := last
        let mut same := same
        for i in [0:4] do
          if bit r.mask i then
            match last[i]! with
            | some x => if x != byte r.snap i then same := false
            | none => last := last.set! i (some (byte r.snap i))
        return (last, n + 1, same)
      else (last, n, same)
    let agree := same && n > 1
    let full := ent.size ≥ C.maxRecs
    for (info, definite) in p.lines do
      if agree && full then outs := outs.push { info := { info with suffix := .wwFull }, definite := false }
      else if agree && S.aread then
        outs := outs.push { info := { info with suffix := .wwAread }, definite := false }
      else if agree then
        outs := outs.push { info := { info with suffix := .wwBenign }, definite := false }
      else outs := outs.push { info, definite }
  return ({ S with ww := #[], wwAt := {} }, outs)

/-! ## What the interpreter knows of the program -/

/-- Does `i` establish or depend on non-relaxed ordering (a fence, a non-relaxed atomic, an
unrecognized `air.atomic.*` signature, or an unknown non-AIR/non-LLVM call)? Fails closed (`true`)
on unrecognized `air.atomic.*` signatures and checks both success and failure orderings on
`cmpxchg`. When no instruction in the module does, relaxed atomics cannot create any happens-before
edge, so a branch controlling only relaxed atomics does not taint synchronisation (`ctlSync`). -/
def hasOrdering (i : Instr) : Bool :=
  match i.op with
  | .fence _ => true
  | .atomicrmw _ _ _ o => o != .monotonic && o != .unordered
  | .cmpxchg _ _ _ s f _ =>
    (s != .monotonic && s != .unordered) || (f != .monotonic && f != .unordered)
  | .call n _ args _ =>
    if !(n.startsWith "air." || n.startsWith "llvm.") then true
    else if n.startsWith "air.atomic.fence" then true
    else if n.startsWith "air.atomic." then
      match (n.drop 11).toString.splitOn "." with
      | sp :: k :: _ =>
        if !(sp == "global" || sp == "local" || sp == "generic") then true
        else if k == "load" then
          match (args[1]? : Option Value) with | some (.int _ 0) => false | _ => true
        else if k == "cmpxchg" then
          match (args[3]? : Option Value), (args[4]? : Option Value) with
          | some (.int _ 0), some (.int _ 0) => false
          | _, _ => true
        else if ["store", "xchg", "add", "sub", "and", "or", "xor", "min", "max"].contains k then
          match (args[2]? : Option Value) with | some (.int _ 0) => false | _ => true
        else true
      | _ => true
    else false
  | _ => false

/-- Can the instruction order memory accesses of other threads (`FnCompiler._may_sync`)? -/
def maySync (i : Instr) : Bool :=
  match i.op with
  | .fence _ | .atomicrmw .. | .cmpxchg .. => true
  | .call n .. => !(n.startsWith "air." || n.startsWith "llvm.") ||
      ["air.wg.barrier", "air.atomic.", "air.load.system_coherent", "air.store.system_coherent",
       "air.load.device_coherent", "air.store.device_coherent"].any (n.startsWith ·)
  | _ => false

def maySyncBarOnly (i : Instr) : Bool :=
  match i.op with
  | .call n .. => n.startsWith "air.wg.barrier"
  | _ => false

/-- `machine._uses_atomics`: aligned with `maySync`/`hasOrdering` — returns `true` on atomic or
coherent intrinsics, LLVM `atomicrmw`/`cmpxchg`/`fence`, and unknown non-`air.`/non-`llvm.`
external declarations (or calls to undeclared external non-`air.`/non-`llvm.` functions). -/
def usesAtomics (m : Module) : Bool :=
  m.functions.any fun f =>
    if f.isDecl then
      !(f.name.startsWith "air." || f.name.startsWith "llvm.") ||
      ["air.atomic.", "air.load.system_coherent", "air.store.system_coherent",
       "air.load.device_coherent", "air.store.device_coherent"].any (f.name.startsWith ·)
    else f.blocks.any fun b => b.instrs.any fun i =>
      match i.op with
      | .atomicrmw .. | .cmpxchg .. | .fence _ => true
      | .call n .. =>
        !(n.startsWith "air." || n.startsWith "llvm.") && (m.function? n).all (·.isDecl)
      | _ => false

/-- The local names an instruction reads (Python `Instr.args`, and with `phi` a phi's incoming
values). -/
def opLocals (phi : Bool := true) : Op → List String
  | .bin _ a b | .icmp _ a b | .fcmp _ a b | .store a b _ | .extractelement a b
  | .shufflevector a b _ | .insertvalue a b _ | .atomicrmw _ a b _ => locs [a, b]
  | .fneg a | .freeze a | .cast _ a _ | .load _ a _ | .condbr a _ _ | .switch a _ _
  | .extractvalue a _ => locs [a]
  | .select a b c | .insertelement a b c | .cmpxchg a b c _ _ _ => locs [a, b, c]
  | .phi inc => if phi then locs (inc.map (·.1)) else []
  | .gep _ b idx => locs (b :: idx)
  | .alloca _ c _ => locs c.toList
  | .call _ _ args _ => locs args
  | .ret v => locs v.toList
  | _ => []
where
  locs (vs : List Value) : List String := vs.filterMap fun
    | .local n _ => some n
    | _ => none

/-- An atomic load (`compile._ATOMIC_LOAD`, matched at the start of the name). -/
def atomicLoad (n : String) : Bool :=
  n.startsWith "air.load.system_coherent" || n.startsWith "air.load.device_coherent" ||
    (n.startsWith "air.atomic." && match ((n.drop 11).toString.splitOn ".") with
      | w :: l :: _ => !w.isEmpty && w.all (fun ch => ch.isAlphanum || ch == '_') && l.startsWith "load"
      | _ => false)

/-- `FnCompiler._is_poll`: block `b` loops to itself, its only synchronisations are atomic loads,
and its branch decides on a value they read. -/
def isPoll (b : Block) : Bool :=
  match (b.instrs.back?.map (·.op) : Option Op) with
  | some (.condbr c tl fl) =>
    if !(tl == b.label || fl == b.label) then false
    else if b.instrs.any (fun i => maySync i && !(match i.op with
        | .call n .. => atomicLoad n
        | _ => false)) then false
    else
      let loads := b.instrs.filterMap fun i => if maySync i then i.res else none
      let defs (n : String) := b.instrs.find? (·.res == some n)
      -- the values the condition depends on, within the block
      let rec go (fuel : Nat) (work : List String) (seen : List String) : Bool :=
        match fuel, work with
        | 0, _ | _, [] => false
        | f + 1, v :: rest =>
          if seen.contains v then go f rest seen
          else match defs v with
            | none => go f rest seen
            | some i => loads.contains v || go f (opLocals false i.op ++ rest) (v :: seen)
      go (b.instrs.size * 8 + 8) (match c with | .local n _ => [n] | _ => []) []
  | _ => false

/-- Per defined function and block: a branch there controls a region with a barrier, fence or
atomic, unless it is a spin-wait's own loop (`CBlock.ctl_sync`). -/
def ctlSync (m : Module) (mp : Monitor.MProg) : Array (Array Bool) :=
  let fs := (m.functions.filter (!·.isDecl)).toArray
  let ordered := fs.any fun f => f.blocks.any fun b => b.instrs.any hasOrdering
  let syncInstr := if ordered then maySync else maySyncBarOnly
  (fs.zip mp.fns).map fun (f, mf?) => match mf? with
    | none => #[]
    | some mf =>
      let sync := f.blocks.map fun b => b.instrs.any syncInstr
      (List.range f.blocks.size).toArray.map fun bi =>
        (mf.info.graph[bi]?.getD #[]).size ≥ 2 &&
          let inR := ((mf.info.regions[bi]?).map (·.1)).getD #[]
          let region := (List.range inR.size).filter (inR[·]!)
          region.any (sync.getD · false) && !(region == [bi] && isPoll f.blocks[bi]!)

/-- `compile._flag_reads` over every defined function: `if (flag[i] == C) store(flag[i], K)`
with nothing else under the branch; load line to store line. Also the load lines of such a
pattern whose pointers are not both a local or a global (`unsure`: Python compares any values). -/
def flagReads (m : Module) : Std.HashMap Nat Nat × Std.HashSet Nat := Id.run do
  let mut out : Std.HashMap Nat Nat := {}
  let mut unsure : Std.HashSet Nat := {}
  for f in m.functions do
    let mut uses : Std.HashMap String Nat := {}
    for b in f.blocks do
      for i in b.instrs do
        for n in opLocals true i.op do
          uses := uses.insert n (uses.getD n 0 + 1)
    for b in f.blocks do
      let some t := b.instrs.back? | continue
      let .condbr (.local cn _) tl fl := t.op | continue
      if uses.get? cn != some 1 then continue
      let defs (n : String) : Option Instr := b.instrs.find? (·.res == some n)
      let some c := defs cn | continue
      let .icmp p ca cb := c.op | continue
      if !(p == .eq || p == .ne) then continue
      let firstLocal := [ca, cb].findSome? fun v => match v with
        | .local n _ => some n
        | _ => none
      let some ld := firstLocal.bind defs | continue
      let .load (.int bits) ptr al := ld.op | continue
      let some lres := ld.res | continue
      if ld.flags.contains "volatile" || uses.get? lres != some 1 then continue
      if !([ca, cb].any fun v => v matches .int ..) || bits > 32 || al.getD 0 * 8 < bits then continue
      for (side, other) in [(tl, fl), (fl, tl)] do
        let some sb := f.blocks.find? (·.label == side) | continue
        if sb.instrs.size != 2 then continue
        let st := sb.instrs[0]!
        let .br tgt := sb.instrs[1]!.op | continue
        if tgt != other then continue
        let pv : Option (Value × Value) := match st.op with
          | .call n _ (p :: v :: _) _ =>
            let pre := ["air.atomic.global.store.i", "air.atomic.local.store.i"].find? (n.startsWith ·)
            match pre with
            | some s => if ["8", "16", "32"].contains (n.drop s.length).toString then some (p, v) else none
            | none => none
          | .store v p _ => if st.flags.contains "volatile" then none else some (p, v)
          | _ => none
        let some (sp, sv) := pv | continue
        let sameTy := match sv with
          | .int (.int w) _ => w == bits
          | _ => false
        if !sameTy then continue
        match sp, ptr with
        | .local a _, .local b _ | .global a _, .global b _ => if a == b then out := out.insert ld.line st.line
        | .local .., .global .. | .global .., .local .. => pure ()
        | _, _ => unsure := unsure.insert ld.line
  return (out, unsure)

end AIRLean.Sem.RaceDet
