import AIRLean.Check.ReplayDefs
import AIRLean.Sem.Mem

/-!
# Soundness theorems for stage-B witness replay (`AIRLean.Check.Replay`)

Decoupled from runtime definitions in `AIRLean.Check.ReplayDefs` so `airlean-bin` does not compile
or link proof terms.
-/

namespace AIRLean.Check.Replay
open Lean AIRLean.IR AIRLean.Sem AIRLean.Rec AIRLean.Rec.Cert

theorem unknown_freeze (x pz : Val) : Eval.selectVal (.int 1 1) x x pz = .ok x := rfl
theorem unknown_approx (a b pz : Val) : Eval.selectVal (.poison (.int 1)) a b pz = .ok pz := rfl
theorem unknownHook_mono (l : Nat) (v : Val) (n : UInt8) : unknownHook true l v n = true := by simp [unknownHook]

theorem approxOps_udiv {P : Type} (o : Ops P) (poisonOf : Ty → Option Val) (fl : Flags)
    (v : UInt64) (y r : Val) (h : o.ibin .udiv fl (.int 32) (.int 32 v) y = .ok r)
    (lo : ApproxRules.udivWrongFrom ≤ v) (hi : v < ApproxRules.two32) :
    (approxOps o poisonOf).ibin .udiv fl (.int 32) (.int 32 v) y = .ok (.poison (.int 32)) := by
  simp [approxOps, h, lo, hi, bind, Except.bind, pure, Except.pure]

theorem approxOps_denormal {P : Type} (o : Ops P) (poisonOf : Ty → Option Val) (op : BinOp)
    (fl : Flags) (a b : UInt64) (f : Sem.Float.FBin) (r : Val)
    (h : o.fbin op fl .float (.flt .float a) (.flt .float b) = .ok r) (hf : Concrete.fbinOf op = some f)
    (ha : Sem.Float.isSub .float a = true) :
    (approxOps o poisonOf).fbin op fl .float (.flt .float a) (.flt .float b) = .ok (.poison (.float .float)) := by
  simp [approxOps, h, hf, ha, bind, Except.bind, pure, Except.pure]

theorem unknownLoads_load {P : Type} (o : Ops P) (poisonOf : Ty → Option Val) (pm : P) (ty : Ty)
    (v x u : Val) (al : Option Nat) (h : o.load pm ty v al = .ok x) (hu : poisonOf ty = some u) :
    (unknownLoads o poisonOf).load pm ty v al = .ok u := by
  simp [unknownLoads, h, hu, bind, Except.bind, pure, Except.pure]

theorem aliasLoc_view {al : Array Alias} {l : Group.Loc} {n : Nat} {a : Alias}
    (h : al.find? (·.view == l.alloc) = some a) (h0 : 0 ≤ l.off := Nat.zero_le _)
    (hn : l.off + n ≤ a.size) (hs : l.space < 4) :
    aliasLoc al l n = ⟨a.space, a.base, a.at_ + l.off⟩ := by
  simp [aliasLoc, h, h0, hn, show ¬ 4 ≤ l.space by omega]

theorem aliasLoc_out {al : Array Alias} {l : Group.Loc} {n : Nat} {a : Alias}
    (h : al.find? (·.view == l.alloc) = some a) (hn : ¬ l.off + n ≤ a.size) :
    aliasLoc al l n = l := by simp [aliasLoc, h, hn]

theorem aliasPtr_view {al : Array Alias} {p : Ptr} {n : Nat} {a : Alias}
    (h : al.find? (·.view == p.alloc) = some a) (h0 : 0 ≤ p.off)
    (hn : p.off + (n : Int) ≤ (a.size : Int)) :
    aliasPtr al p n = ⟨a.base, (a.at_ : Int) + p.off⟩ := by simp [aliasPtr, h, h0, hn]

theorem aliasLoc_neg_off {al : Array Alias} {p : Ptr} {n : Nat} (hneg : p.off < 0) :
    aliasPtr al p n = p := by
  unfold aliasPtr; cases al.find? (·.view == p.alloc) <;> simp; omega

theorem aliasPtr_neg_off_oob {al : Array Alias} {m : Mem} {p : Ptr} {n : Nat} {w : Bool}
    {a : Alloc} (hneg : p.off < 0) (ha : m.get? p.alloc = some a) (hl : a.live = true) :
    m.access (aliasPtr al p n) n w = .error (.oob p.alloc p.off n a.size w) := by
  rw [aliasLoc_neg_off hneg, access_oob_iff m p n w a ha hl]; omega

theorem heapAlias_shared_byte {r1 r2 : HeapAlias.BufRange} {ov : HeapAlias.AliasOverlap}
    (hov : HeapAlias.aliasOverlap r1 r2 = some ov) (hex : ov.exact = true)
    {b1 b2 lo base sp1 sp2 baseSp a1 a2 k : Nat} {al : Array Alias}
    (hb : HeapAlias.pairBases? r1 r2 = some (b1, b2))
    (hlo1 : lo ≤ b1) (hlo2 : lo ≤ b2) (hs1 : sp1 < 4) (hs2 : sp2 < 4)
    (hf1 : al.find? (·.view == a1) = some ⟨a1, r1.len, base, b1 - lo, baseSp⟩)
    (hf2 : al.find? (·.view == a2) = some ⟨a2, r2.len, base, b2 - lo, baseSp⟩)
    (hk : k < ov.span) :
    aliasLoc al ⟨sp1, a1, ov.offA + k⟩ 1 = aliasLoc al ⟨sp2, a2, ov.offB + k⟩ 1 := by
  obtain ⟨_, b1', b2', hb', hall⟩ := HeapAlias.aliasOverlap_exact_sound hov hex
  rw [hb] at hb'; cases hb'; obtain ⟨hphys, hlt1, hlt2⟩ := hall k hk
  rw [aliasLoc_view hf1 (Nat.zero_le _) (by dsimp; omega) hs1,
      aliasLoc_view hf2 (Nat.zero_le _) (by dsimp; omega) hs2]
  congr 1; dsimp only; omega

theorem memcpyStrictOps_memmove {P : Type} (o : Ops P) (ctx : ThreadCtx) (name : String)
    (rty : Ty) (args : Array Val) (m : P) (h : name.startsWith "llvm.memcpy" = false) :
    (memcpyStrictOps o).call ctx name rty args m = o.call ctx name rty args m := by
  simp only [memcpyStrictOps, h, Bool.false_eq_true, ↓reduceIte]

theorem memcpyStrictOps_overlap_err {P : Type} (o : Ops P) (ctx : ThreadCtx) (name : String)
    (rty : Ty) (asD asS : AddrSpace) (dst src : Ptr) (w n : Nat) (m : P)
    (hmc : name.startsWith "llvm.memcpy" = true) (hn64 : n < 2 ^ 64)
    (hov : Concrete.rangesOverlap dst.alloc dst.off src.alloc src.off n = true) :
    (memcpyStrictOps o).call ctx name rty
      #[.ptr asD dst, .ptr asS src, .int w (UInt64.ofNat n)] m =
      .error (.poisonUse "overlapping llvm.memcpy") := by
  have hnt : (UInt64.ofNat n).toNat = n := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hn64]
  simp only [memcpyStrictOps, hmc, ↓reduceIte, GroupEval.natArg]; simp [hnt, hov]

theorem aliasMem_load {M : Type} (al : Array Alias) (mm : Group.Mem M) (m : M) (l : Group.Loc) (n : Nat) :
    (aliasMem al mm).load m l n = mm.load m (aliasLoc al l n) n := by
  unfold aliasMem; split
  · rename_i h; rw [Array.isEmpty_iff.mp h]; rfl
  · rfl

theorem slotAt_load {cd : GroupEval.Codec} {poisonOf : Ty → Option Val} {slots : Array (Nat × Nat × ByteArray)}
    {ty : Ty} {as : AddrSpace} {q : Ptr} {al : Option Nat} {line : Nat}
    (h : slotAt cd poisonOf slots (.load ty (.ptr as q) al line) = none)
    (hover : slotOver slots q (cd.size ty) = true) :
    (∃ p s, ty = .ptr p s) ∧ slotStart slots q = true := by
  unfold slotAt at h
  by_cases hs : slotStart slots q = true <;> cases ty <;> simp_all <;> split at h <;> cases h

theorem mmaUnknown_elems (k k' : FKind) (a b : UInt64) (rest : Array Val) (ia ap : Bool) :
    (mmaUnknown ⟨.vec (#[.flt k a, .flt k' b] ++ rest), ia, ap⟩).val =
      .vec (#[.poison (.float k), .poison (.float k')] ++ rest) := by
  simp only [mmaUnknown, Array.mapIdx_append, unknownElem, Val.vec.injEq]
  congr 1; apply Array.ext; · simp
  · intro i _ _; simp; omega

local macro "peel_outcome" h:ident : tactic =>
  `(tactic| repeat' (first | contradiction | (split at $h:ident)))

private theorem withWitnessThread_confirmed {P : Type} {wit : Nat} {ths : Array (RTh P)}
    {k : RTh P → Outcome} {w : String} (h : withWitnessThread wit ths k = .confirmed w) :
    knownValues ths = none ∧ ∃ r, ths[wit]? = some r ∧ k r = .confirmed w := by
  unfold withWitnessThread at h; peel_outcome h; exact ⟨‹_›, _, ‹_›, h⟩

theorem judgeBarrier_confirmed {P : Type} {c : Claim} {ths : Array (RTh P)}
    {notes : Array Group.Note} {finished : Bool} {w : String}
    (h : judgeBarrier c ths notes finished = .confirmed w) :
    knownValues ths = none ∧ ∃ n ∈ notes, divergesAt c.line n = true := by
  unfold judgeBarrier at h; peel_outcome h
  obtain ⟨i, hi, hp⟩ := Array.any_eq_true.mp ‹_›
  exact ⟨‹_›, _, Array.getElem_mem hi, hp⟩

theorem judgeSimdBarrier_confirmed {P : Type} {c : Claim} {wit : Nat} {ths : Array (RTh P)}
    {finished : Bool} {w : String} (h : judgeSimdBarrier c wit ths finished = .confirmed w) :
    knownValues ths = none ∧ ∃ r, ths[wit]? = some r ∧ r.sgbar.contains c.line = true := by
  obtain ⟨hk, r, hr, h⟩ := withWitnessThread_confirmed h
  peel_outcome h; exact ⟨hk, r, hr, ‹_›⟩

theorem judgeTexRace_confirmed {P : Type} {c : Claim} {wit texIdx : Nat} {coord : Array Nat}
    {lod slice : Nat} {ths : Array (RTh P)} {notes : Array Group.Note} {syncs : Nat}
    {finished : Bool} {w : String}
    (h : judgeTexRace c wit texIdx coord lod slice ths notes syncs finished = .confirmed w) :
    knownValues ths = none ∧ notes.any isDivergence = false ∧ syncs = 0 ∧
    (∀ r ∈ ths, r.orders = 0 ∧ r.sgSync = false) ∧
    ∃ a ∈ ths.foldl (fun acc r => acc ++ r.texEvs) #[],
      ∃ b ∈ ths.foldl (fun acc r => acc ++ r.texEvs) #[],
        a.thread = wit ∧ a.line = c.line ∧ a.texIdx = texIdx ∧
        a.coord = coord ∧ a.lod = lod ∧ a.slice = slice ∧ texConflict a b = true := by
  unfold judgeTexRace at h; dsimp only at h; peel_outcome h
  rename_i hv hndiv hns ha
  simp only [Bool.not_eq_true] at hndiv
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not, Array.any_eq_true, not_exists] at hns
  obtain ⟨i, hi, hb⟩ := List.any_eq_true.mp ha; obtain ⟨j, hj, hp⟩ := List.any_eq_true.mp hb
  have hi' := List.mem_range.mp hi; have hj' := List.mem_range.mp hj
  simp only [Array.getElem?_eq_getElem hi', Array.getElem?_eq_getElem hj', Bool.and_eq_true, beq_iff_eq] at hp
  rcases hp with ⟨⟨⟨⟨⟨⟨⟨ht, hl⟩, hti⟩, hco⟩, hlo⟩, hsl⟩, hcb⟩, _⟩
  refine ⟨hv, hndiv, hns.1, fun r hr => ?_, _, Array.getElem_mem hi', _, Array.getElem_mem hj',
    ht, hl, hti, hco, hlo, hsl, hcb⟩
  obtain ⟨k, hk, rfl⟩ := Array.getElem_of_mem hr; simpa [Bool.not_eq_true] using hns.2 k hk

theorem judgeMisaligned_confirmed {P : Type} {c : Claim} {wit : Nat} {ths : Array (RTh P)}
    {finished : Bool} {w : String} (h : judgeMisaligned c wit ths finished = .confirmed w) :
    knownValues ths = none ∧ ∃ r, ths[wit]? = some r ∧ 0 < r.hits := by
  obtain ⟨hk, r, hr, h⟩ := withWitnessThread_confirmed h; peel_outcome h; exact ⟨hk, r, hr, ‹_›⟩

theorem judgeTensorScope_confirmed {P : Type} {c : Claim} {wit ss ls : Nat} {ths : Array (RTh P)}
    {finished : Bool} {w : String} (h : judgeTensorScope c wit ss ls ths finished = .confirmed w) :
    knownValues ths = none ∧ ∃ r, ths[wit]? = some r ∧ r.tscope = some (c.line, ss, ls) := by
  obtain ⟨hk, r, hr, h⟩ := withWitnessThread_confirmed h
  peel_outcome h; rename_i heq; simp only [Bool.and_eq_true, beq_iff_eq] at heq
  rcases heq with ⟨⟨rfl, rfl⟩, rfl⟩; exact ⟨hk, r, hr, ‹_›⟩

theorem judgeTensorUniform_confirmed {P : Type} {c : Claim} {wit : Nat} {ths : Array (RTh P)}
    {finished : Bool} {w : String} (h : judgeTensorUniform c wit ths finished = .confirmed w) :
    knownValues ths = none ∧ ∃ r, ths[wit]? = some r ∧ r.tuniform = some (c.line, true) := by
  obtain ⟨hk, r, hr, h⟩ := withWitnessThread_confirmed h
  peel_outcome h; rename_i heq; simp only [beq_iff_eq] at heq; subst heq; exact ⟨hk, r, hr, ‹_›⟩

theorem judgeDiffWith_confirmed {what values w : String} {a b : Except String (Array (Array UInt8))}
    (h : judgeDiffWith what values a b = .confirmed w) : ∃ x y, a = .ok x ∧ b = .ok y ∧ x ≠ y := by
  unfold judgeDiffWith at h; peel_outcome h
  rename_i hne; exact ⟨_, _, rfl, rfl, by simpa [bne_iff_ne] using hne⟩

theorem judgeDiff_confirmed {what w : String} {a b : Except String (Array (Array UInt8))}
    (h : judgeDiff what a b = .confirmed w) : ∃ x y, a = .ok x ∧ b = .ok y ∧ x ≠ y :=
  judgeDiffWith_confirmed h

private theorem judgeRaceWith_confirmed {t : Array Race.Item} {res : Race.Outcome}
    {syncNote : String} {exact : Option String} {complete : Bool}
    {every : Unit → Option String} {w : String}
    (h : judgeRaceWith t res syncNote exact complete every = .confirmed w) :
    exact = none ∧ ∃ p, res = .confirmed p := by
  unfold judgeRaceWith at h; peel_outcome h; exact ⟨rfl, _, rfl⟩

private theorem judgeRaceWith_refuted {t : Array Race.Item} {res : Race.Outcome}
    {syncNote : String} {exact : Option String} {complete : Bool}
    {every : Unit → Option String} {w : String}
    (h : judgeRaceWith t res syncNote exact complete every = .refuted w) :
    exact = none ∧ complete = true ∧ every () = none ∧ res = .none w := by
  unfold judgeRaceWith at h; peel_outcome h
  cases h; exact ⟨rfl, by cases complete <;> simp_all, ‹_›, rfl⟩

theorem judgeRaceScoped_confirmed {t : Array Race.Item} {orders devOrders : Nat} {rc : Race.Claim}
    {exact : Option String} {complete : Bool} {every : Unit → Option String} {w : String}
    (h : judgeRaceScoped t orders devOrders rc exact complete every = .confirmed w) :
    exact = none ∧ ∃ p, Race.judgeScoped t orders devOrders complete rc = .confirmed p :=
  judgeRaceWith_confirmed h

theorem judgeRaceScoped_refuted {t : Array Race.Item} {orders devOrders : Nat} {rc : Race.Claim}
    {exact : Option String} {complete : Bool} {every : Unit → Option String} {w : String}
    (h : judgeRaceScoped t orders devOrders rc exact complete every = .refuted w) :
    exact = none ∧ complete = true ∧ every () = none ∧
      Race.judgeScoped t orders devOrders complete rc = .none w :=
  judgeRaceWith_refuted h

theorem judgeRace_confirmed {t : Array Race.Item} {orders : Nat} {rc : Race.Claim}
    {exact : Option String} {complete : Bool} {every : Unit → Option String} {w : String}
    (h : judgeRace t orders rc exact complete every = .confirmed w) :
    exact = none ∧ ∃ p, Race.judge t orders complete rc = .confirmed p :=
  judgeRaceWith_confirmed h

theorem judgeRace_refuted {t : Array Race.Item} {orders : Nat} {rc : Race.Claim}
    {exact : Option String} {complete : Bool} {every : Unit → Option String} {w : String}
    (h : judgeRace t orders rc exact complete every = .refuted w) :
    exact = none ∧ complete = true ∧ every () = none ∧ Race.judge t orders complete rc = .none w :=
  judgeRaceWith_refuted h

theorem judgeRaceSync_confirmed {t : Array Race.Item} {u : Array SyncRace.SyncItem}
    {orders : Nat} {rc : Race.Claim} {exact : Option String}
    {complete allDone syncTrunc : Bool} {every : Unit → Option String} {w : String}
    (h : judgeRaceSync t u orders rc exact complete allDone syncTrunc every = .confirmed w) :
    exact = none ∧
      ((orders = 0 ∧ ∃ p, Race.judge t 0 complete rc = .confirmed p) ∨
       (orders ≠ 0 ∧ allDone = true ∧ syncTrunc = false ∧
         ∃ p, SyncRace.judgeSync u complete rc = .confirmed p)) := by
  unfold judgeRaceSync at h; split at h
  · rename_i ho; obtain ⟨hex, p, hp⟩ := judgeRace_confirmed h
    exact ⟨hex, .inl ⟨by simpa using ho, p, hp⟩⟩
  · rename_i ho; peel_outcome h; rename_i had htr _ p hp _ _ _
    exact ⟨rfl, .inr ⟨by simpa using ho, by simpa using had, by simpa using htr, p, hp⟩⟩

theorem judgeRaceSync_refuted {t : Array Race.Item} {u : Array SyncRace.SyncItem}
    {orders : Nat} {rc : Race.Claim} {exact : Option String}
    {complete allDone syncTrunc : Bool} {every : Unit → Option String} {w : String}
    (h : judgeRaceSync t u orders rc exact complete allDone syncTrunc every = .refuted w) :
    orders = 0 ∧ exact = none ∧ complete = true ∧ every () = none ∧
      Race.judge t 0 complete rc = .none w := by
  unfold judgeRaceSync at h; split at h
  · rename_i ho; obtain ⟨hex, hc, he, hj⟩ := judgeRace_refuted h
    exact ⟨by simpa using ho, hex, hc, he, hj⟩
  · peel_outcome h

theorem judgeStale_confirmed {a b : Except String (Array (Array UInt8) × Nat × Nat)} {w : String}
    (h : judgeStale a b = .confirmed w) :
    ∃ x y seen hits s' h', a = .ok (x, seen, hits) ∧ b = .ok (y, s', h') ∧ 0 < hits ∧ x ≠ y := by
  unfold judgeStale at h; peel_outcome h
  rename_i x seen hits y s' h' h0 hne
  exact ⟨x, y, seen, hits, s', h', rfl, rfl, by simp at h0; omega, by simpa using hne⟩

private theorem past_empty_of_not_any {P : Type} {ths : Array (RTh P)}
    (hp : ¬ (ths.any (!·.past.isEmpty) = true)) : ∀ r ∈ ths, r.past = #[] := fun r hr => by
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hr
  cases hpe : ths[i].past.isEmpty
  · exact absurd (Array.any_eq_true.mpr ⟨i, hi, by simp [hpe]⟩) hp
  · exact Array.isEmpty_iff.mp hpe

theorem judgeNonResident_confirmed {P : Type} (c : Claim) (wit : Nat) (ths : Array (RTh P))
    (notes : Array Group.Note) (fin : Bool) (w : String)
    (h : judgeNonResident c wit ths notes fin = .confirmed w) :
    choices ths notes = none ∧ (∀ r ∈ ths, r.past = #[]) ∧ ∃ r, ths[wit]? = some r ∧ 0 < r.hits := by
  unfold judgeNonResident at h; peel_outcome h
  exact ⟨Option.eq_none_iff_forall_ne_some.mpr ‹_›, past_empty_of_not_any ‹_›, _, ‹_›, ‹_›⟩

theorem judgeNonResident_refuted {P : Type} (c : Claim) (wit : Nat) (ths : Array (RTh P))
    (notes : Array Group.Note) (fin : Bool) (w : String)
    (h : judgeNonResident c wit ths notes fin = .refuted w) :
    choices ths notes = none ∧ (∀ r ∈ ths, r.past = #[]) ∧ fin = true ∧ ∃ r, ths[wit]? = some r ∧ r.hits = 0 := by
  unfold judgeNonResident at h; peel_outcome h
  exact ⟨Option.eq_none_iff_forall_ne_some.mpr ‹_›, past_empty_of_not_any ‹_›, ‹_›, _, ‹_›, by omega⟩

/-- A single pure or memory-reading replay step executed by `proveCycleLoop`, indexed by alias
views, volatile lines, writable keys, codec, and accumulated private `(loaded, stored)` sets. -/
inductive CycleStep {P M : Type} (ops : Ops P) (q : Eval.Prog) (bytes : Group.Mem M)
    (cd : GroupEval.Codec) (ga : Array GA) (al : Array Alias)
    (vol wkeys : Std.HashSet Nat) (mem0 : M) :
    Eval.Thread × P → Std.HashSet Nat × Std.HashSet Nat →
    Eval.Thread × P → Std.HashSet Nat × Std.HashSet Nat → Prop where
  | next {t t' : Eval.Thread} {pm pm' : P} {u : Bool}
      {loaded stored loaded' stored' : Std.HashSet Nat} :
      proveCyclePure ga al vol wkeys t ((q.fns.getD t.fn default).code.getD t.pc default) loaded stored =
        .ok (loaded', stored') →
      Eval.step ops q unknownHook t pm false = .next t' pm' u →
      u = false → t'.notes = t.notes →
      cycleBadDst ((q.fns.getD t.fn default).code.getD t.pc default) t'.regs = false →
      CycleStep ops q bytes cd ga al vol wkeys mem0 (t, pm) (loaded, stored) (t', pm') (loaded', stored')
  | load {t t' : Eval.Thread} {pm pm' : P} {ev : ThreadEvent} {u : Bool}
      {loaded stored loaded' stored' : Std.HashSet Nat}
      {ty : Ty} {as : AddrSpace} {ptr : Ptr} {alOpt : Option Nat} {l : Nat}
      {bs : ByteArray} {v : Val} :
      proveCyclePure ga al vol wkeys t ((q.fns.getD t.fn default).code.getD t.pc default) loaded stored =
        .ok (loaded', stored') →
      Eval.step ops q unknownHook t pm false = .stop ev t' pm' u →
      u = false → t'.notes = t.notes →
      gaEvent ga ev = .load ty (.ptr as ptr) alOpt l →
      vol.contains l = false →
      ptr.alloc ≠ 0 →
      wkeys.contains ptr.alloc = false →
      wkeys.contains (canonAlloc al ptr.alloc) = false →
      ptr.off ≥ 0 →
      bytes.load mem0 ⟨as, ptr.alloc, ptr.off.toNat⟩ (cd.size ty) = .ok bs →
      (cd.size ty < bs.size → (bs.extract (cd.size ty) bs.size).data.any (· != stInit) = false) →
      cd.dec ty (bs.extract 0 (cd.size ty)) = .ok v →
      deepPoison v = false →
      deepUndef v = false →
      CycleStep ops q bytes cd ga al vol wkeys mem0 (t, pm) (loaded, stored)
        (Eval.resume t' (some v), pm') (if as == 0 then loaded'.insert ptr.alloc else loaded', stored')
  | store {t t' : Eval.Thread} {pm pm' : P} {ev : ThreadEvent} {u : Bool}
      {loaded stored loaded' stored' : Std.HashSet Nat}
      {ty : Ty} {val : Val} {as : AddrSpace} {ptr : Ptr} {alOpt : Option Nat} {l : Nat}
      {bs : ByteArray} :
      proveCyclePure ga al vol wkeys t ((q.fns.getD t.fn default).code.getD t.pc default) loaded stored =
        .ok (loaded', stored') →
      Eval.step ops q unknownHook t pm false = .stop ev t' pm' u →
      u = false → t'.notes = t.notes →
      gaEvent ga ev = .store ty val (.ptr as ptr) alOpt l →
      as ≠ 2 →
      cd.allocSpace ptr.alloc ≠ some 2 →
      cd.allocSpace (canonAlloc al ptr.alloc) ≠ some 2 →
      ptr.alloc ≠ 0 →
      ptr.off ≥ 0 →
      bytes.load mem0 ⟨as, ptr.alloc, ptr.off.toNat⟩ (cd.size ty) = .ok bs →
      CycleStep ops q bytes cd ga al vol wkeys mem0 (t, pm) (loaded, stored)
        (Eval.resume t' none, pm') (loaded', if as == 0 then stored'.insert ptr.alloc else stored')

/-- Reflexive-transitive closure of `CycleStep` indexed by step count and accumulated private
`(loaded, stored)` sets. -/
inductive CycleSteps {P M : Type} (ops : Ops P) (q : Eval.Prog) (bytes : Group.Mem M)
    (cd : GroupEval.Codec) (ga : Array GA) (al : Array Alias)
    (vol wkeys : Std.HashSet Nat) (mem0 : M) :
    Nat → Eval.Thread × P → Std.HashSet Nat × Std.HashSet Nat →
    Eval.Thread × P → Std.HashSet Nat × Std.HashSet Nat → Prop where
  | zero (s : Eval.Thread × P) (ls : Std.HashSet Nat × Std.HashSet Nat) :
      CycleSteps ops q bytes cd ga al vol wkeys mem0 0 s ls s ls
  | cons {k : Nat} {s₁ s₂ s₃ : Eval.Thread × P}
      {ls₁ ls₂ ls₃ : Std.HashSet Nat × Std.HashSet Nat} :
      CycleStep ops q bytes cd ga al vol wkeys mem0 s₁ ls₁ s₂ ls₂ →
      CycleSteps ops q bytes cd ga al vol wkeys mem0 k s₂ ls₂ s₃ ls₃ →
      CycleSteps ops q bytes cd ga al vol wkeys mem0 (k + 1) s₁ ls₁ s₃ ls₃

private theorem cycleSteps_snoc {P M : Type} {ops : Ops P} {q : Eval.Prog} {bytes : Group.Mem M}
    {cd : GroupEval.Codec} {ga : Array GA} {al : Array Alias}
    {vol wkeys : Std.HashSet Nat} {mem0 : M}
    {k : Nat} {s₁ s₂ s₃ : Eval.Thread × P}
    {ls₁ ls₂ ls₃ : Std.HashSet Nat × Std.HashSet Nat}
    (h1 : CycleSteps ops q bytes cd ga al vol wkeys mem0 k s₁ ls₁ s₂ ls₂)
    (h2 : CycleStep ops q bytes cd ga al vol wkeys mem0 s₂ ls₂ s₃ ls₃) :
    CycleSteps ops q bytes cd ga al vol wkeys mem0 (k + 1) s₁ ls₁ s₃ ls₃ := by
  induction h1 with
  | zero _ _ => exact .cons h2 (.zero _ _)
  | cons hs _ ih => exact .cons hs (ih h2)

private theorem proveCyclePure_any_sets {ga : Array GA} {al : Array Alias}
    {vol wkeys : Std.HashSet Nat} {t : Eval.Thread} {ins : Eval.PI}
    {l1 s1 l2 s2 : Std.HashSet Nat}
    (h : proveCyclePure ga al vol wkeys t ins l1 s1 = .ok (l2, s2))
    (l1' s1' : Std.HashSet Nat) :
    ∃ l2' s2', proveCyclePure ga al vol wkeys t ins l1' s1' = .ok (l2', s2') := by
  unfold proveCyclePure at h ⊢
  cases hop : ins.op <;> simp only [hop] at h ⊢
  case atomicrmw | cmpxchg | fence | alloca | sync | call | ret | fault => cases h
  case ext =>
    split at h <;> rename_i hc
    · exact ⟨l1', s1', by simp [hc]⟩
    · cases h
  case load ty p align =>
    split at h <;> rename_i hv
    · cases h
    · cases hgp : gaPtr ga (Eval.fetch t.regs p) with
      | ptr as ptr =>
        simp only [hgp, hv, Bool.false_eq_true, ↓reduceIte] at h ⊢
        split at h <;> rename_i h0
        · cases h
        · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h ⊢
          split at h <;> rename_i has
          · exact ⟨l1'.insert ptr.alloc, s1', by simp [has]⟩
          · simp only [has, Bool.false_eq_true, ↓reduceIte] at h ⊢
            split at h <;> rename_i hw
            · cases h
            · exact ⟨l1', s1', by simp [hw]⟩
      | _ => simp [hgp, hv] at h
  case store ty v p align =>
    cases hgp : gaPtr ga (Eval.fetch t.regs p) with
    | ptr as ptr =>
      simp only [hgp] at h ⊢
      split at h <;> rename_i h0
      · cases h
      · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h ⊢
        split at h <;> rename_i has
        · exact ⟨l1', s1'.insert ptr.alloc, by simp [has]⟩
        · exact ⟨l1', s1', by simp [has]⟩
    | _ => simp [hgp] at h
  all_goals exact ⟨l1', s1', rfl⟩

private theorem cycleStep_any_sets {P M : Type} {ops : Ops P} {q : Eval.Prog} {bytes : Group.Mem M}
    {cd : GroupEval.Codec} {ga : Array GA} {al : Array Alias}
    {vol wkeys : Std.HashSet Nat} {mem0 : M}
    {s₁ s₂ : Eval.Thread × P} {ls₁ ls₂ : Std.HashSet Nat × Std.HashSet Nat}
    (h : CycleStep ops q bytes cd ga al vol wkeys mem0 s₁ ls₁ s₂ ls₂)
    (ls₁' : Std.HashSet Nat × Std.HashSet Nat) :
    ∃ ls₂', CycleStep ops q bytes cd ga al vol wkeys mem0 s₁ ls₁' s₂ ls₂' := by
  cases h with
  | next hp hs hu hn hd =>
    obtain ⟨l', s', hp'⟩ := proveCyclePure_any_sets hp ls₁'.1 ls₁'.2
    exact ⟨(l', s'), .next hp' hs hu hn hd⟩
  | load hp hs hu hn hga hv ha hw1 hw2 ho hl hni hd hdp hdu =>
    obtain ⟨l', s', hp'⟩ := proveCyclePure_any_sets hp ls₁'.1 ls₁'.2
    exact ⟨(_, s'), .load hp' hs hu hn hga hv ha hw1 hw2 ho hl hni hd hdp hdu⟩
  | store hp hs hu hn hga ha2 hc2 hca2 ha ho hl =>
    obtain ⟨l', s', hp'⟩ := proveCyclePure_any_sets hp ls₁'.1 ls₁'.2
    exact ⟨(l', _), .store hp' hs hu hn hga ha2 hc2 hca2 ha ho hl⟩

private theorem cycleSteps_any_sets {P M : Type} {ops : Ops P} {q : Eval.Prog} {bytes : Group.Mem M}
    {cd : GroupEval.Codec} {ga : Array GA} {al : Array Alias}
    {vol wkeys : Std.HashSet Nat} {mem0 : M}
    {k : Nat} {s₁ s₂ : Eval.Thread × P} {ls₁ ls₂ : Std.HashSet Nat × Std.HashSet Nat}
    (h : CycleSteps ops q bytes cd ga al vol wkeys mem0 k s₁ ls₁ s₂ ls₂)
    (ls₁' : Std.HashSet Nat × Std.HashSet Nat) :
    ∃ ls₂', CycleSteps ops q bytes cd ga al vol wkeys mem0 k s₁ ls₁' s₂ ls₂' := by
  induction h generalizing ls₁' with
  | zero s _ => exact ⟨ls₁', .zero s ls₁'⟩
  | cons hs _ ih =>
    obtain ⟨lsMid, hs'⟩ := cycleStep_any_sets hs ls₁'
    obtain ⟨lsEnd, hr'⟩ := ih lsMid
    exact ⟨lsEnd, .cons hs' hr'⟩

private theorem proveCycleLoop_confirmed_aux {P M : Type} (ops : Ops P) (q : Eval.Prog)
    (bytes : Group.Mem M) (cd : GroupEval.Codec) (ga : Array GA) (al : Array Alias)
    (vol wkeys : Std.HashSet Nat) (mem0 : M) (line wit maxEntries : Nat)
    (sInit : Eval.Thread × P) (ls0 : Std.HashSet Nat × Std.HashSet Nat) :
    ∀ (fuel : Nat) (st : CycleSt P) (w : String),
      (∃ kR lsR, CycleSteps ops q bytes cd ga al vol wkeys mem0 kR sInit ls0 (st.t, st.pm) lsR) →
      (st.started = true →
        ∃ k₀ k₁ s₀ lsInit,
          CycleSteps ops q bytes cd ga al vol wkeys mem0 k₀ sInit ls0 s₀ lsInit ∧
          CycleSteps ops q bytes cd ga al vol wkeys mem0 k₁ s₀ ({}, {}) (st.t, st.pm) (st.loaded, st.stored) ∧
          s₀.1.fn = st.snapFn ∧ s₀.1.stack = [] ∧ s₀.1.pc = st.snapPc ∧ s₀.1.regs = st.snap) →
      proveCycleLoop ops q bytes cd ga al vol wkeys mem0 line wit maxEntries fuel st = .confirmed w →
      ∃ (k₀ k : Nat) (s₀ s₁ : Eval.Thread × P) (lsInit : Std.HashSet Nat × Std.HashSet Nat)
        (loaded stored : Std.HashSet Nat),
        k ≥ 1 ∧
        CycleSteps ops q bytes cd ga al vol wkeys mem0 k₀ sInit ls0 s₀ lsInit ∧
        CycleSteps ops q bytes cd ga al vol wkeys mem0 k s₀ ({}, {}) s₁ (loaded, stored) ∧
        s₁.1.fn = s₀.1.fn ∧ s₁.1.stack = [] ∧ s₁.1.pc = s₀.1.pc ∧
        s₁.1.regs.size = s₀.1.regs.size ∧
        (∀ i < s₀.1.regs.size, replayValEq s₁.1.regs[i]! s₀.1.regs[i]! = true) ∧
        (∀ a ∈ loaded.toList, stored.contains a = false)
  | 0, _, _, _, _, h => by rw [proveCycleLoop] at h; cases h
  | fuel + 1, st, w, hreach, hsnap, h => by
    rw [proveCycleLoop] at h; dsimp only at h
    cases hpure : proveCyclePure ga al vol wkeys st.t ((q.fns.getD st.t.fn default).code.getD st.t.pc default) st.loaded st.stored with
    | error _ => simp only [hpure] at h; cases h
    | ok ls =>
      simp only [hpure] at h
      cases hst : Eval.step ops q unknownHook st.t st.pm false with
      | next t' pm' u =>
        simp only [hst] at h
        by_cases hbad : (u || t'.notes != st.t.notes) = true
        · simp only [hbad, ↓reduceIte] at h; cases h
        · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h
          have hu : u = false := by
            simp only [Bool.or_eq_true, bne_iff_ne, not_or, Decidable.not_not, Bool.not_eq_true] at hbad
            exact hbad.1
          have hnotes : t'.notes = st.t.notes := by
            simp only [Bool.or_eq_true, bne_iff_ne, not_or, Decidable.not_not, Bool.not_eq_true] at hbad
            exact hbad.2
          by_cases hdst : cycleBadDst ((q.fns.getD st.t.fn default).code.getD st.t.pc default) t'.regs = true
          · simp only [hdst, ↓reduceIte] at h; cases h
          · simp only [hdst, Bool.false_eq_true, ↓reduceIte] at h
            have hdstF : cycleBadDst ((q.fns.getD st.t.fn default).code.getD st.t.pc default) t'.regs = false :=
              Bool.eq_false_iff.mpr hdst
            have hstep : CycleStep ops q bytes cd ga al vol wkeys mem0
                (st.t, st.pm) (st.loaded, st.stored) (t', pm') (ls.1, ls.2) :=
              .next hpure hst hu hnotes hdstF
            obtain ⟨kR, lsR, hkR⟩ := hreach
            obtain ⟨lsR', hstepR⟩ := cycleStep_any_sets hstep lsR
            have hreach' : ∃ kR' lsR', CycleSteps ops q bytes cd ga al vol wkeys mem0 kR' sInit ls0 (t', pm') lsR' :=
              ⟨kR + 1, lsR', cycleSteps_snoc hkR hstepR⟩
            have hsnapKeep : st.started = true →
                ∃ k₀ k₁ s₀ lsInit,
                  CycleSteps ops q bytes cd ga al vol wkeys mem0 k₀ sInit ls0 s₀ lsInit ∧
                  CycleSteps ops q bytes cd ga al vol wkeys mem0 k₁ s₀ ({}, {}) (t', pm') (ls.1, ls.2) ∧
                  s₀.1.fn = st.snapFn ∧ s₀.1.stack = [] ∧ s₀.1.pc = st.snapPc ∧ s₀.1.regs = st.snap := fun hs => by
              obtain ⟨k₀, k₁, s₀, lsInit, h0, h1, hfn, hstk, hpc, hrg⟩ := hsnap hs
              exact ⟨k₀, k₁ + 1, s₀, lsInit, h0, cycleSteps_snoc h1 hstep, hfn, hstk, hpc, hrg⟩
            split at h
            · by_cases hstarted : st.started = true
              · simp only [hstarted, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                obtain ⟨k₀, k₁, s₀, lsInit, h0, h1, hfn, hstk, hpc, hrg⟩ := hsnap hstarted
                by_cases hmatch : (t'.fn == st.snapFn && t'.stack.isEmpty && t'.pc == st.snapPc && t'.regs.size == st.snap.size &&
                    (List.range st.snap.size).all (fun i => replayValEq t'.regs[i]! st.snap[i]!)) = true
                · simp only [hmatch, ↓reduceIte] at h
                  split at h; · cases h
                  rename_i hdisj
                  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
                    List.isEmpty_iff_length_eq_zero, List.length_eq_zero_iff] at hmatch
                  refine ⟨k₀, k₁ + 1, s₀, (t', pm'), lsInit, ls.1, ls.2, by omega, h0,
                    cycleSteps_snoc h1 hstep, hfn ▸ hmatch.1.1.1.1, hmatch.1.1.1.2,
                    hpc ▸ hmatch.1.1.2, hrg ▸ hmatch.1.2, hrg ▸ hmatch.2, fun a ha => ?_⟩
                  cases hc : ls.2.contains a
                  · rfl
                  · exact absurd (List.any_eq_true.mpr ⟨a, ha, hc⟩) hdisj
                · simp only [hmatch, Bool.false_eq_true, ↓reduceIte] at h
                  split at h; · cases h
                  by_cases hpow : st.power = st.lam
                  · simp only [hpow, beq_self_eq_true, ↓reduceIte] at h
                    split at h; · cases h
                    rename_i hstk'
                    have hstkEmpty : t'.stack = [] := by
                      cases hs' : t'.stack <;> simp_all
                    exact proveCycleLoop_confirmed_aux ops q bytes cd ga al vol wkeys mem0 line wit maxEntries
                      sInit ls0 fuel _ w hreach'
                      (fun _ => ⟨kR + 1, 0, (t', pm'), lsR', cycleSteps_snoc hkR hstepR, .zero _ _, rfl, hstkEmpty, rfl, rfl⟩) h
                  · simp only [hpow, beq_iff_eq, ↓reduceIte] at h
                    exact proveCycleLoop_confirmed_aux ops q bytes cd ga al vol wkeys mem0 line wit maxEntries
                      sInit ls0 fuel _ w hreach' (fun _ => hsnapKeep hstarted) h
              · have hsf : st.started = false := Bool.eq_false_iff.mpr hstarted
                simp only [hsf, Bool.not_false, ↓reduceIte] at h
                split at h; · cases h
                rename_i hstk'
                have hstkEmpty : t'.stack = [] := by cases hs' : t'.stack <;> simp_all
                exact proveCycleLoop_confirmed_aux ops q bytes cd ga al vol wkeys mem0 line wit maxEntries
                  sInit ls0 fuel _ w hreach'
                  (fun _ => ⟨kR + 1, 0, (t', pm'), lsR', cycleSteps_snoc hkR hstepR, .zero _ _, rfl, hstkEmpty, rfl, rfl⟩) h
            · exact proveCycleLoop_confirmed_aux ops q bytes cd ga al vol wkeys mem0 line wit maxEntries
                sInit ls0 fuel _ w hreach' hsnapKeep h
      | stop ev t' pm' u =>
        simp only [hst] at h
        by_cases hbad : (u || t'.notes != st.t.notes) = true
        · simp only [hbad, ↓reduceIte] at h; cases h
        · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h
          have hu : u = false := by
            simp only [Bool.or_eq_true, bne_iff_ne, not_or, Decidable.not_not, Bool.not_eq_true] at hbad
            exact hbad.1
          have hnotes : t'.notes = st.t.notes := by
            simp only [Bool.or_eq_true, bne_iff_ne, not_or, Decidable.not_not, Bool.not_eq_true] at hbad
            exact hbad.2
          cases hga : gaEvent ga ev with
          | load ty ptr al' l =>
            simp only [hga] at h
            cases ptr with
            | ptr as qptr =>
              dsimp only at h
              by_cases hlbad : (vol.contains l || qptr.alloc == 0 || wkeys.contains qptr.alloc || wkeys.contains (canonAlloc al qptr.alloc)) = true
              · simp only [hlbad, ↓reduceIte] at h; cases h
              · simp only [hlbad, Bool.false_eq_true, ↓reduceIte] at h
                simp only [Bool.or_eq_true, beq_iff_eq, not_or, Bool.not_eq_true] at hlbad
                by_cases hneg : qptr.off < 0
                · simp only [hneg, ↓reduceIte] at h; cases h
                · simp only [hneg, ↓reduceIte] at h
                  have hge : qptr.off ≥ 0 := by omega
                  cases hld : bytes.load mem0 ⟨as, qptr.alloc, qptr.off.toNat⟩ (cd.size ty) with
                  | error _ => simp only [hld] at h; cases h
                  | ok bs =>
                    simp only [hld] at h
                    by_cases huninit : (cd.size ty < bs.size && (bs.extract (cd.size ty) bs.size).data.any (· != stInit)) = true
                    · simp only [huninit, ↓reduceIte] at h; cases h
                    · simp only [huninit, Bool.false_eq_true, ↓reduceIte] at h
                      have huninitOk : cd.size ty < bs.size → (bs.extract (cd.size ty) bs.size).data.any (· != stInit) = false := fun hlt => by
                        simp only [Bool.and_eq_true, not_and, Bool.not_eq_true] at huninit
                        exact huninit (decide_eq_true hlt)
                      cases hdec : cd.dec ty (bs.extract 0 (cd.size ty)) with
                      | error _ => simp only [hdec] at h; cases h
                      | ok v =>
                        simp only [hdec] at h
                        by_cases hvp : (deepPoison v || deepUndef v) = true
                        · simp only [hvp, ↓reduceIte] at h; cases h
                        · simp only [hvp, Bool.false_eq_true, ↓reduceIte] at h
                          simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hvp
                          have hstep : CycleStep ops q bytes cd ga al vol wkeys mem0
                              (st.t, st.pm) (st.loaded, st.stored)
                              (Eval.resume t' (some v), pm')
                              (if as == 0 then ls.1.insert qptr.alloc else ls.1, ls.2) :=
                            .load hpure hst hu hnotes hga hlbad.1.1.1 hlbad.1.1.2 hlbad.1.2 hlbad.2
                              hge hld huninitOk hdec hvp.1 hvp.2
                          obtain ⟨kR, lsR, hkR⟩ := hreach
                          obtain ⟨lsR', hstepR⟩ := cycleStep_any_sets hstep lsR
                          exact proveCycleLoop_confirmed_aux ops q bytes cd ga al vol wkeys mem0 line wit maxEntries
                            sInit ls0 fuel _ w ⟨kR + 1, lsR', cycleSteps_snoc hkR hstepR⟩ (fun hs => by
                              obtain ⟨k₀, k₁, s₀, lsInit, h0, h1, hfn, hstk, hpc, hrg⟩ := hsnap hs
                              exact ⟨k₀, k₁ + 1, s₀, lsInit, h0, cycleSteps_snoc h1 hstep, hfn, hstk, hpc, hrg⟩) h
            | _ => cases h
          | store ty val ptr al' l =>
            simp only [hga] at h
            cases ptr with
            | ptr as qptr =>
              dsimp only at h
              by_cases hsbad : (as == 2 || cd.allocSpace qptr.alloc == some 2 ||
                  cd.allocSpace (canonAlloc al qptr.alloc) == some 2 || qptr.alloc == 0 || qptr.off < 0) = true
              · simp only [hsbad, ↓reduceIte] at h; cases h
              · simp only [hsbad, Bool.false_eq_true, ↓reduceIte] at h
                simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hsbad
                have hge : qptr.off ≥ 0 := by omega
                cases hld : bytes.load mem0 ⟨as, qptr.alloc, qptr.off.toNat⟩ (cd.size ty) with
                | error _ => simp only [hld] at h; cases h
                | ok bs =>
                  simp only [hld] at h
                  have hstep : CycleStep ops q bytes cd ga al vol wkeys mem0
                      (st.t, st.pm) (st.loaded, st.stored)
                      (Eval.resume t' none, pm')
                      (ls.1, if as == 0 then ls.2.insert qptr.alloc else ls.2) :=
                    .store hpure hst hu hnotes hga hsbad.1.1.1.1 hsbad.1.1.1.2 hsbad.1.1.2 hsbad.1.2 hge hld
                  obtain ⟨kR, lsR, hkR⟩ := hreach
                  obtain ⟨lsR', hstepR⟩ := cycleStep_any_sets hstep lsR
                  exact proveCycleLoop_confirmed_aux ops q bytes cd ga al vol wkeys mem0 line wit maxEntries
                    sInit ls0 fuel _ w ⟨kR + 1, lsR', cycleSteps_snoc hkR hstepR⟩ (fun hs => by
                      obtain ⟨k₀, k₁, s₀, lsInit, h0, h1, hfn, hstk, hpc, hrg⟩ := hsnap hs
                      exact ⟨k₀, k₁ + 1, s₀, lsInit, h0, cycleSteps_snoc h1 hstep, hfn, hstk, hpc, hrg⟩) h
            | _ => cases h
          | _ => simp only [hga] at h; cases h

theorem proveCycleLoop_confirmed {P M : Type} (ops : Ops P) (q : Eval.Prog) (bytes : Group.Mem M)
    (cd : GroupEval.Codec) (ga : Array GA) (al : Array Alias) (vol wkeys : Std.HashSet Nat)
    (mem0 : M) (line wit maxEntries : Nat)
    (fuel : Nat) (st : CycleSt P) (w : String)
    (hsnap : st.started = true →
      ∃ k₁ s₀, CycleSteps ops q bytes cd ga al vol wkeys mem0 k₁ s₀ ({}, {}) (st.t, st.pm) (st.loaded, st.stored) ∧
        s₀.1.fn = st.snapFn ∧ s₀.1.stack = [] ∧ s₀.1.pc = st.snapPc ∧ s₀.1.regs = st.snap)
    (h : proveCycleLoop ops q bytes cd ga al vol wkeys mem0 line wit maxEntries fuel st = .confirmed w) :
    ∃ (k : Nat) (s₀ s₁ : Eval.Thread × P) (loaded stored : Std.HashSet Nat),
      k ≥ 1 ∧
      CycleSteps ops q bytes cd ga al vol wkeys mem0 k s₀ ({}, {}) s₁ (loaded, stored) ∧
      s₁.1.fn = s₀.1.fn ∧ s₁.1.stack = [] ∧ s₁.1.pc = s₀.1.pc ∧
      s₁.1.regs.size = s₀.1.regs.size ∧
      (∀ i < s₀.1.regs.size, replayValEq s₁.1.regs[i]! s₀.1.regs[i]! = true) ∧
      (∀ a ∈ loaded.toList, stored.contains a = false) := by
  cases hs : st.started with
  | false =>
    obtain ⟨_, k, s₀, s₁, _, loaded, stored, hk, _, hcyc, hfn, hstk, hpc, hsz, hregs, hdisj⟩ :=
      proveCycleLoop_confirmed_aux ops q bytes cd ga al vol wkeys mem0 line wit maxEntries
        (st.t, st.pm) (st.loaded, st.stored) fuel st w ⟨0, _, .zero _ _⟩ (fun h => by simp [hs] at h) h
    exact ⟨k, s₀, s₁, loaded, stored, hk, hcyc, hfn, hstk, hpc, hsz, hregs, hdisj⟩
  | true =>
    obtain ⟨k₁, s₀, h1, hfn, hstk, hpc, hrg⟩ := hsnap hs
    obtain ⟨_, k, s₀', s₁, _, loaded, stored, hk, _, hcyc, hfn', hstk', hpc', hsz, hregs, hdisj⟩ :=
      proveCycleLoop_confirmed_aux ops q bytes cd ga al vol wkeys mem0 line wit maxEntries
        s₀ ({}, {}) fuel st w ⟨k₁, _, h1⟩ (fun _ => ⟨0, k₁, s₀, ({}, {}), .zero _ _, h1, hfn, hstk, hpc, hrg⟩) h
    exact ⟨k, s₀', s₁, loaded, stored, hk, hcyc, hfn', hstk', hpc', hsz, hregs, hdisj⟩

theorem proveCycleReplay_confirmed {P M : Type} (ops : Ops P) (q : Eval.Prog)
    (bytes : Group.Mem M) (cd : GroupEval.Codec) (ga : Array GA) (al : Array Alias) (f : Function)
    (wkeys : Std.HashSet Nat) (t0 : Eval.Thread) (pm0 : P) (mem0 : M)
    (line wit : Nat) (w : String)
    (h : proveCycleReplay ops q bytes cd ga al f wkeys t0 pm0 mem0 line wit = .confirmed w) :
    t0.stack = [] ∧
      ∃ (k₀ k : Nat) (s₀ s₁ : Eval.Thread × P) (lsInit : Std.HashSet Nat × Std.HashSet Nat)
        (loaded stored : Std.HashSet Nat),
        k ≥ 1 ∧
        CycleSteps ops q bytes cd ga al (replayVolatileLines f) wkeys mem0 k₀ (t0, pm0) ({}, {}) s₀ lsInit ∧
        CycleSteps ops q bytes cd ga al (replayVolatileLines f) wkeys mem0 k s₀ ({}, {}) s₁ (loaded, stored) ∧
        s₁.1.fn = s₀.1.fn ∧ s₁.1.stack = [] ∧ s₁.1.pc = s₀.1.pc ∧
        s₁.1.regs.size = s₀.1.regs.size ∧
        (∀ i < s₀.1.regs.size, replayValEq s₁.1.regs[i]! s₀.1.regs[i]! = true) ∧
        (∀ a ∈ loaded.toList, stored.contains a = false) := by
  unfold proveCycleReplay at h; split at h
  · cases h
  · exact ⟨by cases hs : t0.stack <;> simp_all,
      proveCycleLoop_confirmed_aux ops q bytes cd ga al (replayVolatileLines f) wkeys mem0 line wit _
        (t0, pm0) ({}, {}) _ _ w ⟨0, ({}, {}), .zero _ _⟩ (fun h => by cases h) h⟩

theorem judge_confirmed {P : Type} (names : Array (Nat × String)) (priv : Nat → Bool)
    (c : Claim) (wit : Nat) (ths : Array (RTh P)) (notes : Array Group.Note)
    (stop : Option Group.Stop) (w : String)
    (h : judge names priv c wit ths notes stop = .confirmed w) :
    choices ths notes = none ∧ ∃ tg f, stop = some (.fault tg (some wit) c.line f) ∧
      same names priv c.expect f = true := by
  unfold judge at h; dsimp only at h; peel_outcome h
  all_goals (simp_all <;> exact ⟨_, _, ⟨rfl, rfl⟩, by assumption⟩)

end AIRLean.Check.Replay
