import AIRLean.Hazard.CmdOrderFast

/-!
# The inter-dispatch verdict rules

The tiers of `airlean/hazard/` (docs/findings.md, "Inter-dispatch findings") as Lean functions
that `lake exe airlean-bin hazardcheck` evaluates; the Python computes the observations and takes the tier
from here. Each rule comes with a theorem saying what a DEFINITE (or CONFIRMED) verdict
concludes and from which observations. Facts measured on Apple M4 (docs/apple-gpu.md section 6)
are hypotheses of those theorems, never axioms:

* `race_definite` — **dispatch-race**: the ordering verdict is "unordered" (decided by
  `CmdOrder.verdictFast`, so `CmdOrder.definite_sound` applies: no chain of synchronisation
  orders the pair), and a byte both operations access exactly holds, in the two orders, values
  known to differ, in a relation and direction that, by hypothesis `hM4` (`hazards.ordering*`),
  runs in both orders on M4. None of the cases never measured to overlap applies (`unmeasured`).
* `threads_definite`, `tgmem_definite`, `tgmem_suspect_works` — **launch-limit**: by hypothesis
  `hskip` (`hazards.limits`: more threads per threadgroup than the pipeline or device allows ⇒ the
  dispatch is skipped silently) the dispatch did not run; by `hcorrupt` (threadgroup memory past
  64 KiB is not kept) its threadgroup memory is corrupt; between 32 and 64 KiB it is only SUSPECT.
* `gpu_error_confirmed` — **gpu-error**: the status Error was observed, its code is one the
  program causes, and later work bound a buffer of the failed command buffer.
* `host_definite` — **host-race** (preview): a CPU read of a byte that an in-flight dispatch
  writes, with known different values before and after, and nothing in the trace orders them.
* `unwritten_definite` — **unwritten-read** (preview): every observation the rule needs holds.

Observations are inputs: the access sets and snapshot bytes (from the Python interpreter until
the Lean evaluator), the bindings' declared access (`may_write`), the command
buffers' error codes and statuses, and the AIR facts named below. The GPU replays that make
dispatch-race and launch-limit CONFIRMED stay in Python: they are observations.
-/

namespace AIRLean.HazardRules
open AIRLean.CmdOrder

/-- A finding's tier (`none`: no finding). -/
inductive Tier where
  | none | suspect | definite | confirmed
  deriving DecidableEq, Repr

/-! ## dispatch-race -/

/-- `Order.relation`, refined as `Order.ordered` does (partial barriers, tracked buffers across
queues). -/
inductive Rel where
  | concurrent | partialBarrier | crossEncoder | crossEncoderMtl4 | crossCB | crossQueue | crossQueueTracked | icbCall
  deriving DecidableEq, Repr

/-- Read after write, write after read, write after write (`a` encoded before `b`). -/
inductive Dir where
  | raw | war | waw
  deriving DecidableEq, Repr

/-- `airlean/hazard/races.py` `OBSERVED_UNORDERED`: the unordered relations MEASURED to overlap on Apple M4, in
every direction (docs/apple-gpu.md 6): one concurrent encoder without a barrier, two commands of
one `executeCommandsInBuffer` call in a serial encoder without `setBarrier` between them, two
Metal 4 compute encoders of one command buffer without a queue barrier or fence
(`hazards.ordering_mtl4`), untracked buffers (or Metal 4 operations) across command buffers of
one queue, and untracked buffers (or Metal 4 operations) across queues. -/
def measured : Rel → Dir → Bool
  | .concurrent, _ => true
  | .icbCall, _ => true
  | .crossEncoderMtl4, _ => true
  | .crossCB, _ => true
  | .crossQueue, _ => true
  | _, _ => false

/-- One byte of the buffer as the two access sets show it (`access.decide`): access states
(0 not accessed, 1 exact, 2 at an address or on a path that depends on unknown data) of reads,
writes and atomics of `a` and of `b`; whether each run covered every threadgroup (`ac`, `bc`);
the final value each wrote (data, state 1 exact); the byte before each (data, valid 1). -/
structure Byte where
  ar : Nat
  aw : Nat
  ax : Nat
  br : Nat
  bw : Nat
  bx : Nat
  ac : Bool
  bc : Bool
  faD : Nat
  faS : Nat
  fbD : Nat
  fbS : Nat
  aiD : Nat
  aiV : Nat
  biD : Nat
  biV : Nat
  deriving Repr

namespace Byte
variable (x : Byte)

/-- An exact conflict: one side writes (or RMWs) the byte exactly and the other accesses it
exactly (`decide`'s seven pairs). -/
def hit : Bool :=
  (x.aw == 1 && (x.br == 1 || x.bw == 1 || x.bx == 1)) || (x.ar == 1 && (x.bw == 1 || x.bx == 1)) ||
    (x.ax == 1 && (x.bw == 1 || x.br == 1))

def writes : Bool := x.aw != 0 || x.bw != 0

/-- `_same_value`'s direction: both write (WAW), only `a` writes (RAW), only `b` (WAR). -/
def dir : Dir := if x.aw != 0 && x.bw != 0 then .waw else if x.aw != 0 then .raw else .war

/-- `_same_value`'s `known`: no write at an unknown address; each written value exact from a
run of every threadgroup; the byte before the only writer known. -/
def known : Bool :=
  x.aw != 2 && x.bw != 2 && (x.aw == 0 || (x.ac && x.faS == 1)) && (x.bw == 0 || (x.bc && x.fbS == 1)) &&
    (!(x.aw != 0 && x.bw == 0) || x.aiV == 1) && (!(x.bw != 0 && x.aw == 0) || x.biV == 1)

/-- The value the byte shows in direction `d` when the two run in program order (`true`) or the
later-encoded access first: what `b` reads (RAW), what `a` reads (WAR), the final value (WAW). -/
def seen : Dir → Bool → Nat
  | .raw, true => x.faD
  | .raw, false => x.aiD
  | .war, true => x.biD
  | .war, false => x.fbD
  | .waw, true => x.fbD
  | .waw, false => x.faD

/-- The direction this byte backs a DEFINITE in: an exact conflict with a write whose values in
the two orders are known and differ. -/
def backs : Option Dir :=
  if x.hit && x.writes && x.known && x.seen x.dir true != x.seen x.dir false then some x.dir else none

end Byte

section Race
variable (t : Trace)

/-- `Order.relation` with `Order.ordered`'s refinements, for a pair that is not ordered (in a
serial encoder: two commands of one indirect command buffer call). -/
def relation (a b : Op) (u : Nat) : Rel :=
  if a.enc = b.enc then
    if ∃ br ∈ t.barriers, br.enc = a.enc ∧ a.n < br.n ∧ br.n < b.n then .partialBarrier
    else if (t.enc a.enc).any (!·.concurrent) && decide (InCall t a b) then .icbCall
    else .concurrent
  else if a.cb = b.cb then
    if isMtl4 t a && isMtl4 t b then .crossEncoderMtl4 else .crossEncoder
  else if ∃ ca ∈ (t.cb a.cb).toList, ∃ cb ∈ (t.cb b.cb).toList, ca.q ≠ 0 ∧ ca.q = cb.q then .crossCB
  else if t.untracked u = true || (isMtl4 t a && isMtl4 t b) then .crossQueue
  else .crossQueueTracked

/-- What the trace says beyond `Trace`: the blit operations, the indirect command buffer
commands, and whether the process made a Metal 4 queue (whose work is not traced). -/
structure Ctx where
  blits : List Nat
  icb : List Nat
  mtl4 : Bool
  efault : Bool
  opaquePass : Bool := false

/-- In one encoder, an indirect command buffer command encoded after the ordinary dispatch of
the pair `a`, `b` (the earlier one), up to the later one. On Apple M4 (`hazards.ordering_icb`)
work encoded after such a command never overlapped an ordinary dispatch ahead of
it (sequences DI, DID, DII: 0 of 50 runs in each direction), while a pair whose earlier operation
is an ICB command overlapped in every direction (II, I|I, ID, IDI, IID: 49-50 of 50). -/
def icbAfterDirect (cx : Ctx) (a b : Op) : Bool :=
  let (x, y) := if a.n ≤ b.n then (a, b) else (b, a)
  !cx.icb.contains x.n &&
    cx.icb.any fun n => x.n < n && n ≤ y.n && t.ops.any fun o => o.n == n && o.enc == x.enc

/-- A Metal 4 queue barrier on the earlier operation's encoder (as producer), on an intermediate
encoder between the two (as producer), or on the later operation's encoder (as consumer) that did
not order them (e.g. `MTL4VisibilityOptionNone`, wrong stage mask, or encoded on the wrong side
of an op). On Apple M4 (`hazards.ordering_mtl4`) `vis = 0` and mispositioned queue barriers never
overlapped (0 of 20–50 runs), so such pairs stay SUSPECT. -/
def partialMtl4QBarrier (a b : Op) : Bool :=
  let (x, y) := if a.n ≤ b.n then (a, b) else (b, a)
  t.qBarriers.any fun qb =>
    (qb.isProducer &&
      (qb.enc == x.enc || (decide (PriorEnc t x.enc qb.enc) && decide (PriorEnc t qb.enc y.enc)))) ||
    (!qb.isProducer && qb.enc == y.enc)

/-- A Metal 4 stage-annotated fence on the earlier operation's encoder (update) or the later
operation's encoder (wait) that did not order them (wrong stage mask or mispositioned relative
to the op). On Apple M4 such fences never overlapped (0 of 20 runs), so such pairs stay SUSPECT. -/
def partialMtl4Fence (a b : Op) : Bool :=
  let (x, y) := if a.n ≤ b.n then (a, b) else (b, a)
  t.fenceUpd.any (fun u => u.stages.isSome && u.enc == x.enc) ||
  t.fenceWait.any (fun w => w.stages.isSome && w.enc == y.enc)

/-- The measured relations still SUSPECT, because that case was never
measured to overlap or something the recording cannot show may order the pair: MLX fast-synch
fence kernels, unmeasured Metal 4 cases (Metal 3 cross-CB/queue alongside a Metal 4 queue,
mixed Metal 3/4 pairs, Metal 4 blits or ICBs, or a partial/`vis = 0` Metal 4 queue barrier), an
opaque pass, an unknown queue (across queues), two blits, a blit in a command buffer ahead of
the dispatch's in one queue, or an ordinary dispatch followed by an indirect command in a
concurrent encoder. -/
def unmeasured (cx : Ctx) (a b : Op) (r : Rel) : Bool :=
  let cross := r == .crossCB || r == .crossQueue
  let crossM4 := cross || r == .crossEncoderMtl4
  let ba := cx.blits.contains a.n
  let bb := cx.blits.contains b.n
  let m4a := isMtl4 t a
  let m4b := isMtl4 t b
  let bothM4 := m4a && m4b
  let anyM4 := m4a || m4b
  let knownQ (o : Op) : Bool := match t.cb o.cb with | some c => c.q != 0 | none => false
  let ahead : Bool :=
    let (bl, ot) := if ba then (a, b) else (b, a)
    match queuedOf t bl.cb, queuedOf t ot.cb with
    | some qb, some qo => decide (qb < qo)
    | _, _ => true
  (crossM4 && !t.mlx.isEmpty) ||
    ((cross && cx.mtl4 && !bothM4) || (m4a != m4b) ||
      (anyM4 && (ba || bb || cx.icb.contains a.n || cx.icb.contains b.n)) ||
      (bothM4 && (partialMtl4QBarrier t a b || partialMtl4Fence t a b))) ||
    (crossM4 && cx.opaquePass) ||
    (r == .crossQueue && !(knownQ a && knownQ b)) ||
    (ba && bb) || (r == .crossCB && ba != bb && ahead) ||
    (r == .concurrent && icbAfterDirect t cx a b)

/-- The verdict, relation and tier of the pair `a`, `b` on buffer `u` with witness bytes `ws`
(the first byte of each direction that differs, from the access sets): no finding when
ordered; DEFINITE when unordered, some witness backs a measured direction and the case is not
`unmeasured`; SUSPECT otherwise. -/
def raceTier (ix : Index) (gt gf : Graph) (cx : Ctx) (ws : List Byte) (a b : Op) (u : Nat) :
    Except String (Verdict × Rel × Tier) := do
  let v ← verdictFast t ix gt gf a b u
  let r := relation t a b u
  let ok := ws.any fun x => match x.backs with | some d => measured r d | none => false
  return (v, r, if v == .ordered then .none
    else if v == .unordered && ok && !unmeasured t cx a b r && gf.acyclic && ix.eventsMonotonic
    then .definite else .suspect)

/-- **dispatch-race DEFINITE.** Under the hypothesis `hM4` that the measured relations run in
both orders on M4 (`BothOrders r d`: unordered operations of relation `r` can run with the
later-encoded access of direction `d` first), a DEFINITE pair is unordered by `verdict` (so by
nothing the program did, `CmdOrder.definite_sound`), the exact synchronization graph `GE t mw false`
is certified acyclic, recorded event signals are monotonic, and some byte both access exactly shows,
in the two orders, values known to differ. -/
theorem race_definite (mw : Op → Nat → Bool) (BothOrders : Rel → Dir → Prop)
    (hM4 : ∀ r d, measured r d = true → BothOrders r d) (hok : trackedOk t (index t) = true)
    {cx : Ctx} {ws : List Byte} {a b : Op} {u : Nat} {v : Verdict} {r : Rel}
    (h : raceTier t (index t) (graph t mw (index t) true) (graph t mw (index t) false) cx ws a b u =
      .ok (v, r, .definite)) :
    verdict t mw a b u = .unordered ∧ r = relation t a b u ∧ unmeasured t cx a b r = false ∧
      (∀ x, ¬ Plus (GE t mw false) x x) ∧ eventsMonotonicB t = true ∧
      ∃ x ∈ ws, ∃ d, x.backs = some d ∧ BothOrders r d ∧ x.seen d true ≠ x.seen d false := by
  unfold raceTier at h
  cases hv : verdictFast t (index t) (graph t mw (index t) true) (graph t mw (index t) false) a b u with
  | error e => rw [hv] at h; cases h
  | ok v' =>
    rw [hv] at h
    simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, ht⟩ := h
    split at ht
    · cases ht
    split at ht
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.any_eq_true] at hc
      obtain ⟨⟨⟨⟨hu, x, hx, hb⟩, hm⟩, hacyc⟩, hmono⟩ := hc
      subst hu
      rw [index_eventsMonotonic] at hmono
      refine ⟨verdictFast_sound t mw hok hv, rfl, hm,
        acyclic_of_acyclicB t mw hok hacyc, hmono, x, hx, ?_⟩
      cases hd : x.backs with
      | none => rw [hd] at hb; cases hb
      | some d =>
        rw [hd] at hb
        refine ⟨d, rfl, hM4 _ _ hb, ?_⟩
        unfold Byte.backs at hd
        split at hd
        · rename_i hc'
          cases hd
          simp only [Bool.and_eq_true, bne_iff_ne] at hc'
          exact hc'.2
        · cases hd
    · cases ht

end Race

/-! ## launch-limit -/

/-- MEASURED and DOCUMENTED (`airlean/hazard/assumptions.py`, docs/apple-gpu.md 6): 1024 threads per
threadgroup; 32 KiB of threadgroup memory (the API's limit); 64 KiB usable on M4. -/
def maxThreads : Nat := 1024
def tgApi : Nat := 32768
def tgWorks : Nat := 65536

/-- A recorded launch: threads per threadgroup, the pipeline's `maxTotalThreadsPerThreadgroup`
(0: not recorded), whether it was dispatched with `dispatchThreads` / `dispatchThreadgroups`,
static threadgroup memory and the dynamic lengths of the threadgroup arguments the kernel
declares (`none`: unknown). -/
structure Launch where
  tpt : List Nat
  maxTotal : Nat
  grid : Bool
  static : Nat
  dynamic : Option Nat
  /-- Working threadgroup memory ceiling for this hardware profile (49152 on M1/M2, 65536 on M4). -/
  tgLimit : Nat := tgWorks

namespace Launch
variable (l : Launch)

def threads : Nat := (l.tpt.getD 0 1) * (l.tpt.getD 1 1) * (l.tpt.getD 2 1)

def limit : Nat := if l.maxTotal = 0 then maxThreads else min l.maxTotal maxThreads

/-- `check_launch_limits`, threads per threadgroup. -/
def threadsTier : Tier := if l.grid && decide (l.limit < l.threads) then .definite else .none

/-- `check_launch_limits`, threadgroup memory. -/
def tgTier : Tier :=
  match l.dynamic with
  | some d => if l.tgLimit < l.static + d then .definite else if tgApi < l.static + d then .suspect else .none
  | none => .none

/-- **launch-limit DEFINITE (threads).** Under `hskip` (MEASURED, `hazards.limits`: a dispatch
with more threads per threadgroup than the pipeline's limit or 1024 runs no thread and
completes without error), a DEFINITE launch was skipped. -/
theorem threads_definite (Skipped : Launch → Prop)
    (hskip : ∀ l : Launch, l.grid = true → l.limit < l.threads → Skipped l)
    (h : l.threadsTier = .definite) : Skipped l := by
  unfold threadsTier at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact hskip l hc.1 hc.2
  · cases h

/-- **launch-limit DEFINITE (threadgroup memory).** Under `hcorrupt` (MEASURED: bytes of
threadgroup memory past `l.tgLimit` — 48 KiB on M1/M2, 64 KiB on M4 — are not kept, with no error),
a DEFINITE launch has corrupt threadgroup memory. -/
theorem tgmem_definite (Corrupt : Launch → Prop)
    (hcorrupt : ∀ (l : Launch) d, l.dynamic = some d → l.tgLimit < l.static + d → Corrupt l)
    (h : l.tgTier = .definite) : Corrupt l := by
  unfold tgTier at h
  split at h
  · rename_i d hd
    split at h
    · rename_i hc; exact hcorrupt l d hd hc
    · split at h <;> cases h
  · cases h

/-- Between the API's 32 KiB and `l.tgLimit` the verdict is SUSPECT only: MEASURED, such launches
compute correct results on that chip (a portability violation, not an observed failure). -/
theorem tgmem_suspect_works (h : l.tgTier = .suspect) :
    ∃ d, l.dynamic = some d ∧ tgApi < l.static + d ∧ l.static + d ≤ l.tgLimit := by
  unfold tgTier at h
  split at h
  · rename_i d hd
    split at h
    · cases h
    · rename_i hc
      split at h
      · rename_i hc'; exact ⟨d, hd, hc', Nat.le_of_not_lt hc⟩
      · cases h
  · cases h

end Launch

/-! ## gpu-error -/

/-- `gpu_error._PROGRAM_ERROR_CODES`: MTLCommandBufferError codes the program itself causes
(page fault, invalid resource, memoryless, stack overflow); every other code can come from the
machine's load, memory pressure or the driver. -/
def programCodes : List Nat := [3, 9, 10, 12]

/-- A command buffer observed to complete with status Error: its code and whether its error
domain is `MTLCommandBufferErrorDomain` (or none). -/
structure CbError where
  cb : Nat
  code : Option Nat
  domainOk : Bool

section GpuError
variable (t : Trace)

/-- When the failure was seen (the completion handler or a host wait). -/
def failAt (c : Nat) : Option Nat :=
  match t.cb c with
  | some ci => match ci.complete, ci.host with
    | some x, some y => some (min x y)
    | some x, none => some x
    | none, some y => some y
    | none, none => none
  | none => none

/-- Work the program encoded after the failure, in another command buffer, that binds a buffer
an operation of the failed command buffer binds. -/
def LaterUse (c : Nat) : Prop :=
  ∃ k ∈ (failAt t c).toList, ∃ o ∈ t.ops, k < o.n ∧ o.cb ≠ c ∧
    ∃ o' ∈ t.ops, o'.cb = c ∧ ∃ x ∈ o.bufs, x ∈ o'.bufs

instance (c : Nat) : Decidable (LaterUse t c) := by unfold LaterUse; infer_instance

/-- `check_gpu_errors`: CONFIRMED with a program-caused code and later use, else SUSPECT. -/
def gpuErrorTier (e : CbError) : Tier :=
  if decide (LaterUse t e.cb) && e.domainOk && e.code.any programCodes.contains
  then .confirmed else .suspect

/-- **gpu-error CONFIRMED**: the status Error (an observation on the GPU) has a code the program
causes, and the program then encoded work on the failed command buffer's buffers. -/
theorem gpu_error_confirmed (e : CbError) (h : gpuErrorTier t e = .confirmed) :
    LaterUse t e.cb ∧ e.domainOk = true ∧ ∃ c, e.code = some c ∧ c ∈ programCodes := by
  unfold gpuErrorTier at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, Option.any_eq_true] at hc
    obtain ⟨⟨hl, hd⟩, c, hc, hm⟩ := hc
    exact ⟨hl, hd, c, hc, by simpa using hm⟩
  · cases h

end GpuError

/-! ## host-race (preview) -/

/-- A guard-mode trap against one GPU operation (`host._finding`): the trap's position, the
operation, its command buffer and status at the trap (`none`: unknown), whether the CPU wrote,
whether the operation is a dispatch whose launch is recorded, the GPU's write to the byte
(0 none, 1 exact, 2 at an unknown address or access set unknown; for a CPU write, any access),
whether the access set is complete and exact for the buffer (`exactSet`), the value the
dispatch wrote (data, state 1 exact, `complete`: its run covered every threadgroup), the byte
before it (data, valid 1), and whether the kernel may hand data to the CPU through memory
(atomics, fences, coherent or volatile accesses: an AIR fact). -/
structure Trap where
  n : Nat
  op : Op
  cb : Nat
  status : Option Nat
  write : Bool
  dispatch : Bool
  hit : Nat
  exactSet : Bool
  complete : Bool
  finD : Nat
  finS : Nat
  inD : Nat
  inV : Nat
  hostSync : Bool

section Host
variable (t : Trace)

/-- The command buffer, or one queued after it on the same queue,
completed or was waited for before `n`. -/
def DoneBefore (c n : Nat) : Prop :=
  ∃ ci ∈ (t.cb c).toList, ∃ p ∈ t.cbs,
    (p.1 = c ∨ (ci.q ≠ 0 ∧ p.2.q = ci.q ∧
      ∃ k ∈ (queuedOf t p.1).toList, ∃ k0 ∈ (queuedOf t c).toList, k0 < k)) ∧
    ((∃ x ∈ p.2.complete.toList, x < n) ∨ ∃ x ∈ p.2.host.toList, x < n)

/-- Helper for `SeenByHost`: host observed a non-zero event value `≥ g.v` after `cm` and `g.n` and before `n`. -/
def HostObservedEv (cm : Nat) (g : EvCmd) (n : Nat) : Prop :=
  0 < g.v ∧ ∃ h ∈ t.hostEv, cm < h.n ∧ g.n < h.n ∧ h.n < n ∧ h.ev = g.ev ∧ g.v ≤ h.v

instance (cm : Nat) (g : EvCmd) (n : Nat) : Decidable (HostObservedEv t cm g n) := by
  unfold HostObservedEv; infer_instance

/-- Helper for `SeenByHost`: a later Metal 3 command buffer queued after `o.cb` on the same queue
signalled a shared event that the host observed before `n`. -/
def SeenByHostLater (o : Op) (n : Nat) : Prop :=
  ∃ ci ∈ (t.cb o.cb).toList, ci.mtl4 = false ∧ ci.q ≠ 0 ∧ ∃ k0 ∈ (queuedOf t o.cb).toList,
    ∃ g ∈ t.signals, g.cb ≠ o.cb ∧
      ∃ cg ∈ (t.cb g.cb).toList, cg.mtl4 = false ∧ cg.q = ci.q ∧
        ∃ kg ∈ (queuedOf t g.cb).toList, k0 < kg ∧
        ∃ cm ∈ cg.commit.toList, HostObservedEv t cm g n

instance (o : Op) (n : Nat) : Decidable (SeenByHostLater t o n) := by
  unfold SeenByHostLater; infer_instance

/-- The program saw, before `n`, an event value that `o`'s command buffer (or a later command
buffer queued after it on the same Metal 3 queue, or its queue via `qSignals` after its commit)
signals after `o` (and after its command buffer was committed). -/
def SeenByHost (o : Op) (n : Nat) : Prop :=
  (∃ ci ∈ (t.cb o.cb).toList, ∃ k ∈ ci.commit.toList,
    ∃ g ∈ t.signals, g.cb = o.cb ∧ o.n < g.n ∧ HostObservedEv t k g n) ∨
  SeenByHostLater t o n ∨
  (∃ ci ∈ (t.cb o.cb).toList, ci.q ≠ 0 ∧ ∃ k ∈ ci.commit.toList,
    ∃ g ∈ t.qSignals, g.q = ci.q ∧ k < g.n ∧ 0 < g.v ∧
      ∃ h ∈ t.hostEv, g.n < h.n ∧ h.n < n ∧ h.ev = g.ev ∧ g.v ≤ h.v)

/-- The command buffer signals or waits for an event, one ahead of it in its queue (or of unknown
queue) waits for one, or one behind it in its queue (or of unknown queue) signals one (including
Metal 4 queue-level `qSignals` / `qWaits` on its queue or when a queue is unknown). -/
def EventSync (c : Nat) : Prop :=
  (∃ g ∈ t.signals, g.cb = c) ∨ (∃ w ∈ t.waits, w.cb = c) ∨
    (∃ w ∈ t.waits, w.cb ≠ c ∧ ∃ kx ∈ (queuedOf t w.cb).toList, ∃ k ∈ (queuedOf t c).toList, kx < k ∧
      ∀ cx ∈ (t.cb w.cb).toList, ∀ ci ∈ (t.cb c).toList, cx.q = 0 ∨ ci.q = 0 ∨ cx.q = ci.q) ∨
    (∃ g ∈ t.signals, g.cb ≠ c ∧ ∃ k ∈ (queuedOf t c).toList, ∃ kg ∈ (queuedOf t g.cb).toList, k < kg ∧
      ∀ cg ∈ (t.cb g.cb).toList, ∀ ci ∈ (t.cb c).toList, cg.q = 0 ∨ ci.q = 0 ∨ cg.q = ci.q) ∨
    ((∃ g ∈ t.qSignals, ∀ ci ∈ (t.cb c).toList, ci.q = 0 ∨ g.q = 0 ∨ g.q = ci.q) ∨
     (∃ w ∈ t.qWaits, ∀ ci ∈ (t.cb c).toList, ci.q = 0 ∨ w.q = 0 ∨ w.q = ci.q))

/-- The command buffer was committed before the trap. -/
def CommittedBefore (c n : Nat) : Prop := ∃ ci ∈ (t.cb c).toList, ∃ k ∈ ci.commit.toList, k ≤ n

instance (c n : Nat) : Decidable (DoneBefore t c n) := by unfold DoneBefore; infer_instance
instance (o : Op) (n : Nat) : Decidable (SeenByHost t o n) := by unfold SeenByHost; infer_instance
instance (c : Nat) : Decidable (EventSync t c) := by unfold EventSync; infer_instance
instance (c n : Nat) : Decidable (CommittedBefore t c n) := by unfold CommittedBefore; infer_instance

/-- Nothing in the trace orders the trap and the operation, and the command buffer was in flight
(status committed or scheduled). -/
def Racing (x : Trap) : Prop :=
  CommittedBefore t x.cb x.n ∧ ¬ DoneBefore t x.cb x.n ∧ ¬ SeenByHost t x.op x.n ∧
    (x.status = some 2 ∨ x.status = some 3)

/-- The CPU read a byte the dispatch writes exactly, with known values that differ, and nothing
that may synchronise the CPU with the GPU is in sight. -/
def Exact (x : Trap) : Prop :=
  x.write = false ∧ x.dispatch = true ∧ x.hit = 1 ∧ x.complete = true ∧ x.finS = 1 ∧ x.inV = 1 ∧
    x.inD ≠ x.finD ∧ x.hostSync = false

instance (x : Trap) : Decidable (Racing t x) := by unfold Racing; infer_instance
instance (x : Trap) : Decidable (Exact x) := by unfold Exact; infer_instance

/-- `host.check_host_races`' tier: no finding when the trace orders the two (or the command
buffer had completed) or a complete, exact access set misses the byte; DEFINITE for an exact read race with no event, MLX fast-synch fence
kernel or failed system call around it; SUSPECT otherwise. -/
def hostTier (cx : Ctx) (x : Trap) : Tier :=
  if ¬ CommittedBefore t x.cb x.n ∨ DoneBefore t x.cb x.n ∨ SeenByHost t x.op x.n ∨
      (∃ s ∈ x.status.toList, 4 ≤ s) ∨ (x.hit = 0 ∧ x.exactSet = true) then .none
  else if Racing t x ∧ Exact x ∧ ¬ EventSync t x.cb ∧ t.mlx = [] ∧ cx.efault = false then .definite
  else .suspect

/-- **host-race DEFINITE**: the CPU read, at the trap, a byte that a dispatch of a committed
command buffer still in flight writes exactly, with known values before and after that differ
(so the CPU read either one depending on timing), and the trace shows no completion, event or
fence word that orders them. -/
theorem host_definite (cx : Ctx) (x : Trap) (h : hostTier t cx x = .definite) :
    Racing t x ∧ Exact x ∧ ¬ EventSync t x.cb ∧ t.mlx = [] ∧ cx.efault = false := by
  unfold hostTier at h
  split at h
  · cases h
  split at h
  · assumption
  · cases h

end Host

/-! ## unwritten-read (preview) -/

/-- The observations of `unwritten._read` (snapshots and interpreter runs): both snapshots hold
every unwritten byte alike; the reader's snapshot shows the values the producer wrote
(`some false`: it does not; `none`: nothing to compare); the reader's run read generated bytes;
it tainted too many bytes; the reader writes some of the unwritten bytes; a use of them is
untainted. -/
structure Unwritten where
  hold : Bool
  sees : Option Bool
  generated : Bool
  saturated : Bool
  readerWrites : Bool
  clean : Bool

def unwrittenTier (x : Unwritten) : Tier :=
  if x.hold && x.sees == some true && !x.generated && !x.saturated && !x.readerWrites && x.clean
  then .definite else .suspect

/-- **unwritten-read DEFINITE**: every observation the rule needs holds. -/
theorem unwritten_definite (x : Unwritten) (h : unwrittenTier x = .definite) :
    x.hold = true ∧ x.sees = some true ∧ x.generated = false ∧ x.saturated = false ∧
      x.readerWrites = false ∧ x.clean = true := by
  unfold unwrittenTier at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hc
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  · cases h

end AIRLean.HazardRules
