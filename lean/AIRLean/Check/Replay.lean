import AIRLean.Check.ReplayDefs
import AIRLean.Sem.Mem

/-!
# Soundness theorems for stage-B witness replay (`Check/Replay`)

Contains all soundness and confirmation theorems for `AIRLean.Check.Replay`, decoupled from the
runtime replay engine in `AIRLean.Check.ReplayDefs` so `airlean-bin` does not compile or link
proof terms.
-/

namespace AIRLean.Check.Replay
open Lean AIRLean.IR AIRLean.Sem AIRLean.Rec AIRLean.Rec.Cert

/-- A rewritten `freeze` gives its operand: poison and undef lanes stay as they are, an unknown
value never taken as a choice. -/
theorem unknown_freeze (x pz : Val) : Eval.selectVal (.int 1 1) x x pz = .ok x := rfl

/-- A rewritten approximate instruction gives poison of its type, whatever its operands. -/
theorem unknown_approx (a b pz : Val) : Eval.selectVal (.poison (.int 1)) a b pz = .ok pz := rfl

/-- Once a rewritten instruction gave poison, the hook says so for the rest of the run. -/
theorem unknownHook_mono (l : Nat) (v : Val) (n : UInt8) : unknownHook true l v n = true := by
  simp [unknownHook]

/-- A `udiv` of 32 bits whose dividend is in `[2^32 - 128, 2^32)` gives poison (when the
division itself does not fault). -/
theorem approxOps_udiv {P : Type} (o : Ops P) (poisonOf : Ty → Option Val) (fl : Flags)
    (v : UInt64) (y r : Val) (h : o.ibin .udiv fl (.int 32) (.int 32 v) y = .ok r)
    (lo : ApproxRules.udivWrongFrom ≤ v) (hi : v < ApproxRules.two32) :
    (approxOps o poisonOf).ibin .udiv fl (.int 32) (.int 32 v) y = .ok (.poison (.int 32)) := by
  simp [approxOps, h, lo, hi, bind, Except.bind, pure, Except.pure]

/-- An fp32 operation with a denormal first operand gives poison (when it does not fault). -/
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

/-- **Views share their `MTLBuffer`'s bytes.** An access in the bounds of a view (`0 ≤ l.off` and
`l.off + n ≤ a.size`) is made at its offset in the `MTLBuffer`'s allocation: two views of one
`MTLBuffer` reach the same byte for the same offset in it, so what one writes the other reads. -/
theorem aliasLoc_view {al : Array Alias} {l : Group.Loc} {n : Nat} {a : Alias}
    (h : al.find? (·.view == l.alloc) = some a) (h0 : 0 ≤ l.off := Nat.zero_le _)
    (hn : l.off + n ≤ a.size) (hs : l.space < 4) :
    aliasLoc al l n = ⟨a.space, a.base, a.at_ + l.off⟩ := by
  simp [aliasLoc, h, h0, hn, show ¬ 4 ≤ l.space by omega]

/-- An access not in the bounds of its view is the view's own: it faults with the view's bounds. -/
theorem aliasLoc_out {al : Array Alias} {l : Group.Loc} {n : Nat} {a : Alias}
    (h : al.find? (·.view == l.alloc) = some a) (hn : ¬ l.off + n ≤ a.size) :
    aliasLoc al l n = l := by
  simp [aliasLoc, h, hn]

/-- Signed pointer translation within a view's bounds `[0, a.size]`. -/
theorem aliasPtr_view {al : Array Alias} {p : Ptr} {n : Nat} {a : Alias}
    (h : al.find? (·.view == p.alloc) = some a) (h0 : 0 ≤ p.off)
    (hn : p.off + (n : Int) ≤ (a.size : Int)) :
    aliasPtr al p n = ⟨a.base, (a.at_ : Int) + p.off⟩ := by
  simp [aliasPtr, h, h0, hn]

/-- **Negative offsets stay on the view (`P0-8a`)**: a pointer with `p.off < 0` is never translated
into its backing buffer (`aliasPtr al p n = p`), so `Mem.access` faults on it as OOB instead of
aliasing into an earlier offset of the backing buffer. -/
theorem aliasLoc_neg_off {al : Array Alias} {p : Ptr} {n : Nat} (hneg : p.off < 0) :
    aliasPtr al p n = p := by
  unfold aliasPtr
  cases al.find? (·.view == p.alloc) with
  | none => rfl
  | some a =>
    simp only [show ¬ (0 ≤ p.off ∧ p.off + (n : Int) ≤ (a.size : Int)) by omega, ↓reduceIte]

/-- Corollary: `Mem.access` on a live view pointer with negative offset always faults `.oob` on the
view's own bounds even after `aliasPtr`. -/
theorem aliasPtr_neg_off_oob {al : Array Alias} {m : Mem} {p : Ptr} {n : Nat} {w : Bool}
    {a : Alloc} (hneg : p.off < 0) (ha : m.get? p.alloc = some a) (hl : a.live = true) :
    m.access (aliasPtr al p n) n w = .error (.oob p.alloc p.off n a.size w) := by
  rw [aliasLoc_neg_off hneg, access_oob_iff m p n w a ha hl]
  omega

/-- **Exact `MTLHeap` cross-buffer aliasing (`P0-8b`)**: when `HeapAlias.aliasOverlap r1 r2 = some ov`
with `ov.exact = true` and `al` maps `a1` and `a2` into their shared backing allocation `base` at
`b1 - lo` and `b2 - lo`, every overlapping byte `k < ov.span` resolves to the exact same canonical
`Group.Loc`. -/
theorem heapAlias_shared_byte {r1 r2 : HeapAlias.BufRange} {ov : HeapAlias.AliasOverlap}
    (hov : HeapAlias.aliasOverlap r1 r2 = some ov) (hex : ov.exact = true)
    {b1 b2 lo base sp1 sp2 baseSp a1 a2 k : Nat} {al : Array Alias}
    (hb : HeapAlias.pairBases? r1 r2 = some (b1, b2))
    (hlo1 : lo ≤ b1) (hlo2 : lo ≤ b2)
    (hs1 : sp1 < 4) (hs2 : sp2 < 4)
    (hf1 : al.find? (·.view == a1) = some ⟨a1, r1.len, base, b1 - lo, baseSp⟩)
    (hf2 : al.find? (·.view == a2) = some ⟨a2, r2.len, base, b2 - lo, baseSp⟩)
    (hk : k < ov.span) :
    aliasLoc al ⟨sp1, a1, ov.offA + k⟩ 1 = aliasLoc al ⟨sp2, a2, ov.offB + k⟩ 1 := by
  obtain ⟨_, b1', b2', hb', hall⟩ := HeapAlias.aliasOverlap_exact_sound hov hex
  rw [hb] at hb'
  injection hb' with hpair
  cases hpair
  obtain ⟨hphys, hlt1, hlt2⟩ := hall k hk
  rw [aliasLoc_view hf1 (Nat.zero_le _) (by dsimp; omega) hs1,
      aliasLoc_view hf2 (Nat.zero_le _) (by dsimp; omega) hs2]
  have hoff : b1 - lo + (ov.offA + k) = b2 - lo + (ov.offB + k) := by omega
  rw [hoff]

theorem memcpyStrictOps_memmove {P : Type} (o : Ops P) (ctx : ThreadCtx) (name : String)
    (rty : Ty) (args : Array Val) (m : P) (h : name.startsWith "llvm.memcpy" = false) :
    (memcpyStrictOps o).call ctx name rty args m = o.call ctx name rty args m := by
  unfold memcpyStrictOps
  simp only [h, Bool.false_eq_true, ↓reduceIte]

theorem memcpyStrictOps_overlap_err {P : Type} (o : Ops P) (ctx : ThreadCtx) (name : String)
    (rty : Ty) (asD asS : AddrSpace) (dst src : Ptr) (w n : Nat) (m : P)
    (hmc : name.startsWith "llvm.memcpy" = true)
    (hn64 : n < 2 ^ 64)
    (hov : Concrete.rangesOverlap dst.alloc dst.off src.alloc src.off n = true) :
    (memcpyStrictOps o).call ctx name rty
      #[.ptr asD dst, .ptr asS src, .int w (UInt64.ofNat n)] m =
      .error (.poisonUse "overlapping llvm.memcpy") := by
  have hnt : (UInt64.ofNat n).toNat = n := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hn64]
  have h0 : (#[Val.ptr asD dst, Val.ptr asS src, Val.int w (UInt64.ofNat n)])[0]? =
      some (.ptr asD dst) := rfl
  have h1 : (#[Val.ptr asD dst, Val.ptr asS src, Val.int w (UInt64.ofNat n)])[1]? =
      some (.ptr asS src) := rfl
  have h2 : (#[Val.ptr asD dst, Val.ptr asS src, Val.int w (UInt64.ofNat n)])[2]? =
      some (.int w (UInt64.ofNat n)) := rfl
  unfold memcpyStrictOps
  simp only [hmc, ↓reduceIte, h0, h1, h2, GroupEval.natArg, hnt, hov]

/-- Memory with views reads (and writes) every access at `aliasLoc`. -/
theorem aliasMem_load {M : Type} (al : Array Alias) (mm : Group.Mem M) (m : M) (l : Group.Loc) (n : Nat) :
    (aliasMem al mm).load m l n = mm.load m (aliasLoc al l n) n := by
  unfold aliasMem
  split
  · rename_i h
    have : al = #[] := by simpa using h
    subst this
    rfl
  · rfl

/-- **Stored pointers are read only as pointers.** A load the replay makes as usual (`slotAt`
gives none) that touches the bytes of a stored pointer is a load of a pointer at its first byte. -/
theorem slotAt_load {cd : GroupEval.Codec} {poisonOf : Ty → Option Val} {slots : Array (Nat × Nat × ByteArray)}
    {ty : Ty} {as : AddrSpace} {q : Ptr} {al : Option Nat} {line : Nat}
    (h : slotAt cd poisonOf slots (.load ty (.ptr as q) al line) = none)
    (hover : slotOver slots q (cd.size ty) = true) :
    (∃ p s, ty = .ptr p s) ∧ slotStart slots q = true := by
  unfold slotAt at h
  by_cases hs : slotStart slots q = true <;> cases ty <;> simp_all <;> split at h <;> cases h

/-- The two elements a lane holds are poison, whatever they were; the other lanes of the vector
are kept. -/
theorem mmaUnknown_elems (k k' : FKind) (a b : UInt64) (rest : Array Val) (ia ap : Bool) :
    (mmaUnknown ⟨.vec (#[.flt k a, .flt k' b] ++ rest), ia, ap⟩).val =
      .vec (#[.poison (.float k), .poison (.float k')] ++ rest) := by
  simp only [mmaUnknown, Array.mapIdx_append]
  simp only [unknownElem, Val.vec.injEq]
  congr 1
  apply Array.ext
  · simp
  · intro i _ _; simp; omega

theorem judgeBarrier_confirmed {P : Type} {c : Claim} {ths : Array (RTh P)}
    {notes : Array Group.Note} {finished : Bool} {w : String}
    (h : judgeBarrier c ths notes finished = .confirmed w) :
    knownValues ths = none ∧ ∃ n ∈ notes, divergesAt c.line n = true := by
  unfold judgeBarrier at h
  split at h
  · cases h
  · rename_i hv
    split at h
    · rename_i ha
      obtain ⟨i, hi, hp⟩ := Array.any_eq_true.mp ha
      exact ⟨hv, _, Array.getElem_mem hi, hp⟩
    · split at h <;> cases h

theorem judgeSimdBarrier_confirmed {P : Type} {c : Claim} {wit : Nat} {ths : Array (RTh P)}
    {finished : Bool} {w : String} (h : judgeSimdBarrier c wit ths finished = .confirmed w) :
    knownValues ths = none ∧ ∃ r, ths[wit]? = some r ∧ r.sgbar.contains c.line = true := by
  unfold judgeSimdBarrier at h
  split at h
  · cases h
  · cases h
  · rename_i _ _ r hv hr
    split at h
    · exact ⟨hv, r, hr, by assumption⟩
    · split at h
      · cases h
      · split at h <;> cases h

theorem judgeTexRace_confirmed {P : Type} {c : Claim} {wit texIdx : Nat} {coord : Array Nat}
    {lod slice : Nat} {ths : Array (RTh P)} {notes : Array Group.Note} {syncs : Nat}
    {finished : Bool} {w : String}
    (h : judgeTexRace c wit texIdx coord lod slice ths notes syncs finished = .confirmed w) :
    knownValues ths = none ∧ notes.any isDivergence = false ∧ syncs = 0 ∧
    (∀ r ∈ ths, r.orders = 0 ∧ r.sgSync = false) ∧
    ∃ a ∈ ths.foldl (fun acc r => acc ++ r.texEvs) #[],
      ∃ b ∈ ths.foldl (fun acc r => acc ++ r.texEvs) #[],
        a.thread = wit ∧ a.line = c.line ∧ a.texIdx = texIdx ∧
        a.coord = coord ∧ a.lod = lod ∧ a.slice = slice ∧
        texConflict a b = true := by
  unfold judgeTexRace at h
  split at h
  · cases h
  · rename_i hv
    split at h
    · cases h
    · rename_i hndiv
      simp only [Bool.not_eq_true] at hndiv
      split at h
      · cases h
      · rename_i hns
        simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not,
          Array.any_eq_true, not_exists] at hns
        have hsync0 : syncs = 0 := hns.1
        have hord : ∀ r ∈ ths, r.orders = 0 ∧ r.sgSync = false := by
          intro r hr
          obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem hr
          have := hns.2 i hi
          simp only [Bool.not_eq_true] at this
          exact this
        dsimp only at h
        split at h
        · rename_i ha
          obtain ⟨i, hi, hb⟩ := List.any_eq_true.mp ha
          obtain ⟨j, hj, hp⟩ := List.any_eq_true.mp hb
          have hi' := List.mem_range.mp hi
          have hj' := List.mem_range.mp hj
          simp only [Array.getElem?_eq_getElem hi', Array.getElem?_eq_getElem hj',
            Bool.and_eq_true, beq_iff_eq] at hp
          obtain ⟨⟨⟨⟨⟨⟨⟨ht, hl⟩, hti⟩, hco⟩, hlo⟩, hsl⟩, hcb⟩, _⟩ := hp
          exact ⟨hv, hndiv, hsync0, hord, _, Array.getElem_mem hi', _, Array.getElem_mem hj',
            ht, hl, hti, hco, hlo, hsl, hcb⟩
        · split at h <;> cases h

theorem judgeMisaligned_confirmed {P : Type} {c : Claim} {wit : Nat} {ths : Array (RTh P)}
    {finished : Bool} {w : String} (h : judgeMisaligned c wit ths finished = .confirmed w) :
    knownValues ths = none ∧ ∃ r, ths[wit]? = some r ∧ 0 < r.hits := by
  unfold judgeMisaligned at h
  split at h
  · cases h
  · cases h
  · rename_i _ _ r hv hr
    split at h
    · exact ⟨hv, r, hr, by assumption⟩
    · split at h <;> cases h

theorem judgeTensorScope_confirmed {P : Type} {c : Claim} {wit ss ls : Nat} {ths : Array (RTh P)}
    {finished : Bool} {w : String} (h : judgeTensorScope c wit ss ls ths finished = .confirmed w) :
    knownValues ths = none ∧ ∃ r, ths[wit]? = some r ∧ r.tscope = some (c.line, ss, ls) := by
  unfold judgeTensorScope at h
  split at h
  · cases h
  · cases h
  · rename_i _ _ r hv hr
    split at h
    · rename_i line gotSs gotLs hts
      split at h
      · rename_i heq
        simp only [Bool.and_eq_true, beq_iff_eq] at heq
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := heq
        exact ⟨hv, r, hr, hts⟩
      · split at h <;> cases h
    · split at h <;> cases h

theorem judgeTensorUniform_confirmed {P : Type} {c : Claim} {wit : Nat} {ths : Array (RTh P)}
    {finished : Bool} {w : String} (h : judgeTensorUniform c wit ths finished = .confirmed w) :
    knownValues ths = none ∧ ∃ r, ths[wit]? = some r ∧ r.tuniform = some (c.line, true) := by
  unfold judgeTensorUniform at h
  split at h
  · cases h
  · cases h
  · rename_i _ _ r hv hr
    split at h
    · rename_i site htu
      split at h
      · rename_i heq
        simp only [beq_iff_eq] at heq
        subst heq
        exact ⟨hv, r, hr, htu⟩
      · split at h <;> cases h
    · cases h
    · split at h <;> cases h

theorem judgeDiffWith_confirmed {what values w : String} {a b : Except String (Array (Array UInt8))}
    (h : judgeDiffWith what values a b = .confirmed w) : ∃ x y, a = .ok x ∧ b = .ok y ∧ x ≠ y := by
  unfold judgeDiffWith at h
  split at h
  · split at h
    · rename_i x y hne; exact ⟨x, y, rfl, rfl, by simpa using hne⟩
    · cases h
  · cases h
  · cases h

theorem judgeDiff_confirmed {what w : String} {a b : Except String (Array (Array UInt8))}
    (h : judgeDiff what a b = .confirmed w) : ∃ x y, a = .ok x ∧ b = .ok y ∧ x ≠ y :=
  judgeDiffWith_confirmed h

theorem judgeRaceScoped_confirmed {t : Array Race.Item} {orders devOrders : Nat} {rc : Race.Claim}
    {exact : Option String} {complete : Bool} {every : Unit → Option String} {w : String}
    (h : judgeRaceScoped t orders devOrders rc exact complete every = .confirmed w) :
    exact = none ∧ ∃ p, Race.judgeScoped t orders devOrders complete rc = .confirmed p := by
  unfold judgeRaceScoped at h
  split at h
  · cases h
  · split at h
    · split at h
      · cases h
      · exact ⟨rfl, _, by assumption⟩
    · split at h
      · cases h
      · split at h <;> cases h
    all_goals cases h

theorem judgeRaceScoped_refuted {t : Array Race.Item} {orders devOrders : Nat} {rc : Race.Claim}
    {exact : Option String} {complete : Bool} {every : Unit → Option String} {w : String}
    (h : judgeRaceScoped t orders devOrders rc exact complete every = .refuted w) :
    exact = none ∧ complete = true ∧ every () = none ∧
      Race.judgeScoped t orders devOrders complete rc = .none w := by
  unfold judgeRaceScoped at h
  split at h
  · cases h
  · rename_i hex
    split at h
    · split at h <;> cases h
    · rename_i why hj
      split at h
      · cases h
      · rename_i hc
        split at h
        · cases h
        · rename_i he
          cases h
          exact ⟨rfl, by simpa using hc, he, hj⟩
    all_goals cases h

theorem judgeRace_confirmed {t : Array Race.Item} {orders : Nat} {rc : Race.Claim}
    {exact : Option String} {complete : Bool} {every : Unit → Option String} {w : String}
    (h : judgeRace t orders rc exact complete every = .confirmed w) :
    exact = none ∧ ∃ p, Race.judge t orders complete rc = .confirmed p := by
  unfold judgeRace at h
  split at h
  · cases h
  · split at h
    · split at h
      · cases h
      · exact ⟨rfl, _, by assumption⟩
    · split at h
      · cases h
      · split at h <;> cases h
    all_goals cases h

/-- **What a refutation means.** The run is exact and complete, it is evidence for every schedule
(`every` gives none: `Group.loop_raceFree_all` applies), and the judge found no access
conflicting with the claimed one unordered. -/
theorem judgeRace_refuted {t : Array Race.Item} {orders : Nat} {rc : Race.Claim}
    {exact : Option String} {complete : Bool} {every : Unit → Option String} {w : String}
    (h : judgeRace t orders rc exact complete every = .refuted w) :
    exact = none ∧ complete = true ∧ every () = none ∧ Race.judge t orders complete rc = .none w := by
  unfold judgeRace at h
  split at h
  · cases h
  · rename_i hex
    split at h
    · split at h <;> cases h
    · rename_i why hj
      split at h
      · cases h
      · rename_i hc
        split at h
        · cases h
        · rename_i he
          cases h
          exact ⟨rfl, by simpa using hc, he, hj⟩
    all_goals cases h

theorem judgeRaceSync_confirmed {t : Array Race.Item} {u : Array SyncRace.SyncItem}
    {orders : Nat} {rc : Race.Claim} {exact : Option String}
    {complete allDone syncTrunc : Bool} {every : Unit → Option String} {w : String}
    (h : judgeRaceSync t u orders rc exact complete allDone syncTrunc every = .confirmed w) :
    exact = none ∧
      ((orders = 0 ∧ ∃ p, Race.judge t 0 complete rc = .confirmed p) ∨
       (orders ≠ 0 ∧ allDone = true ∧ syncTrunc = false ∧
         ∃ p, SyncRace.judgeSync u complete rc = .confirmed p)) := by
  unfold judgeRaceSync at h
  split at h
  · rename_i ho
    have h0 : orders = 0 := by simpa using ho
    obtain ⟨hex, p, hp⟩ := judgeRace_confirmed h
    exact ⟨hex, .inl ⟨h0, p, hp⟩⟩
  · rename_i ho
    have hne : orders ≠ 0 := by simpa using ho
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i had
        split at h
        · cases h
        · rename_i htr
          split at h
          · rename_i p hp
            split at h
            · exact ⟨rfl, .inr ⟨hne, by simpa using had, by simpa using htr, p, hp⟩⟩
            · cases h
          all_goals cases h

theorem judgeRaceSync_refuted {t : Array Race.Item} {u : Array SyncRace.SyncItem}
    {orders : Nat} {rc : Race.Claim} {exact : Option String}
    {complete allDone syncTrunc : Bool} {every : Unit → Option String} {w : String}
    (h : judgeRaceSync t u orders rc exact complete allDone syncTrunc every = .refuted w) :
    orders = 0 ∧ exact = none ∧ complete = true ∧ every () = none ∧
      Race.judge t 0 complete rc = .none w := by
  unfold judgeRaceSync at h
  split at h
  · rename_i ho
    have h0 : orders = 0 := by simpa using ho
    obtain ⟨hex, hc, he, hj⟩ := judgeRace_refuted h
    exact ⟨h0, hex, hc, he, hj⟩
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · split at h <;> cases h
          all_goals cases h

/-- A confirmation: both runs are evidence, a load at the line read slack, and the tensor storage
they leave differs. -/
theorem judgeStale_confirmed {a b : Except String (Array (Array UInt8) × Nat × Nat)} {w : String}
    (h : judgeStale a b = .confirmed w) :
    ∃ x y seen hits s' h', a = .ok (x, seen, hits) ∧ b = .ok (y, s', h') ∧ 0 < hits ∧ x ≠ y := by
  unfold judgeStale at h
  split at h
  · rename_i x seen hits y s' h'
    split at h
    · split at h <;> cases h
    · split at h
      · rename_i h0 hne
        exact ⟨x, y, seen, hits, s', h', rfl, rfl, by simp at h0; omega, by simpa using hne⟩
      · cases h
  · cases h
  · cases h

/-- `judgeNonResident` confirms only when there are no choices or earlier faults gone past and
the witness thread hit a non-resident GPU address at the claimed line. -/
theorem judgeNonResident_confirmed {P : Type} (c : Claim) (wit : Nat) (ths : Array (RTh P))
    (notes : Array Group.Note) (fin : Bool) (w : String)
    (h : judgeNonResident c wit ths notes fin = .confirmed w) :
    choices ths notes = none ∧ (∀ r ∈ ths, r.past = #[]) ∧
      ∃ r, ths[wit]? = some r ∧ 0 < r.hits := by
  unfold judgeNonResident at h
  split at h
  · cases h
  · next hch =>
    have hch' : choices ths notes = none := by
      cases hc : choices ths notes with
      | none => rfl
      | some why => exact absurd hc (hch why)
    split at h
    · cases h
    · next hp =>
      have hp' : ∀ r ∈ ths, r.past = #[] := by
        intro r hr
        cases hpe : r.past.isEmpty with
        | true => exact Array.isEmpty_iff.mp hpe
        | false =>
          exfalso
          obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hr
          exact hp (Array.any_eq_true.mpr ⟨i, hi, by simp [hpe]⟩)
      split at h
      · cases h
      · next r hr =>
        split at h
        · next hh => exact ⟨hch', hp', r, hr, hh⟩
        · split at h <;> cases h

/-- `judgeNonResident` refutes only when there are no choices or earlier faults gone past, the
threadgroup completed cleanly (`fin = true`), and the witness thread had zero non-resident hits. -/
theorem judgeNonResident_refuted {P : Type} (c : Claim) (wit : Nat) (ths : Array (RTh P))
    (notes : Array Group.Note) (fin : Bool) (w : String)
    (h : judgeNonResident c wit ths notes fin = .refuted w) :
    choices ths notes = none ∧ (∀ r ∈ ths, r.past = #[]) ∧
      fin = true ∧ ∃ r, ths[wit]? = some r ∧ r.hits = 0 := by
  unfold judgeNonResident at h
  split at h
  · cases h
  · next hch =>
    have hch' : choices ths notes = none := by
      cases hc : choices ths notes with
      | none => rfl
      | some why => exact absurd hc (hch why)
    split at h
    · cases h
    · next hp =>
      have hp' : ∀ r ∈ ths, r.past = #[] := by
        intro r hr
        cases hpe : r.past.isEmpty with
        | true => exact Array.isEmpty_iff.mp hpe
        | false =>
          exfalso
          obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hr
          exact hp (Array.any_eq_true.mpr ⟨i, hi, by simp [hpe]⟩)
      split at h
      · cases h
      · next r hr =>
        split at h
        · cases h
        · next hh =>
          split at h
          · next hfin => exact ⟨hch', hp', hfin, r, hr, by omega⟩
          · cases h

/-- `proveCycleLoop` confirms only when it observes a block entry whose `(pc, regs)` matches the
active Brent snapshot under `replayValEq` and whose private loads are disjoint from its private
stores in the cycle. -/
theorem proveCycleLoop_confirmed {P M : Type} (ops : Ops P) (q : Eval.Prog) (bytes : Group.Mem M)
    (cd : GroupEval.Codec) (ga : Array GA) (al : Array Alias) (vol wkeys : Std.HashSet Nat)
    (mem0 : M) (line wit maxEntries : Nat) :
    ∀ (fuel : Nat) (st : CycleSt P) (w : String),
      proveCycleLoop ops q bytes cd ga al vol wkeys mem0 line wit maxEntries fuel st = .confirmed w →
      ∃ (t : Eval.Thread) (snapPc : Nat) (snap : Array Val) (loaded stored : Std.HashSet Nat),
        t.pc = snapPc ∧ t.regs.size = snap.size ∧
        (∀ i < snap.size, replayValEq t.regs[i]! snap[i]! = true) ∧
        (∀ a ∈ loaded.toList, stored.contains a = false)
  | 0, _, _, h => by rw [proveCycleLoop] at h; cases h
  | fuel + 1, st, w, h => by
    rw [proveCycleLoop] at h
    dsimp only at h
    split at h
    · cases h
    · next loaded stored _ =>
      split at h
      · next t' pm' u _ =>
        split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · split at h
              · exact proveCycleLoop_confirmed ops q bytes cd ga al vol wkeys mem0 line wit maxEntries fuel _ w h
              · split at h
                · next hmatch =>
                  split at h
                  · cases h
                  · next hdisj =>
                    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hmatch
                    have hdisj' : ∀ a ∈ loaded.toList, stored.contains a = false := by
                      intro a ha
                      cases hc : stored.contains a with
                      | false => rfl
                      | true => exfalso; exact hdisj (List.any_eq_true.mpr ⟨a, ha, hc⟩)
                    exact ⟨t', st.snapPc, st.snap, loaded, stored, hmatch.1.1, hmatch.1.2, hmatch.2, hdisj'⟩
                · split at h
                  · cases h
                  · exact proveCycleLoop_confirmed ops q bytes cd ga al vol wkeys mem0 line wit maxEntries fuel _ w h
            · exact proveCycleLoop_confirmed ops q bytes cd ga al vol wkeys mem0 line wit maxEntries fuel _ w h
      · next ev t' pm' u _ =>
        split at h
        · cases h
        · split at h
          · split at h
            · cases h
            · split at h
              · cases h
              · split at h
                · cases h
                · split at h
                  · cases h
                  · split at h
                    · cases h
                    · split at h
                      · cases h
                      · exact proveCycleLoop_confirmed ops q bytes cd ga al vol wkeys mem0 line wit maxEntries fuel _ w h
          · split at h
            · cases h
            · split at h
              · cases h
              · exact proveCycleLoop_confirmed ops q bytes cd ga al vol wkeys mem0 line wit maxEntries fuel _ w h
          · cases h

/-- `proveCycleReplay` confirms only when the witness thread starts at the kernel's top frame
(`t0.stack = []`) and repeats a `(pc, regs)` state under `replayValEq` without reading any
private slot also written during the cycle. -/
theorem proveCycleReplay_confirmed {P M : Type} (ops : Ops P) (q : Eval.Prog)
    (bytes : Group.Mem M) (cd : GroupEval.Codec) (ga : Array GA) (al : Array Alias) (f : Function)
    (wkeys : Std.HashSet Nat) (t0 : Eval.Thread) (pm0 : P) (mem0 : M)
    (line wit : Nat) (w : String)
    (h : proveCycleReplay ops q bytes cd ga al f wkeys t0 pm0 mem0 line wit = .confirmed w) :
    t0.stack = [] ∧
      ∃ (t : Eval.Thread) (snapPc : Nat) (snap : Array Val) (loaded stored : Std.HashSet Nat),
        t.pc = snapPc ∧ t.regs.size = snap.size ∧
        (∀ i < snap.size, replayValEq t.regs[i]! snap[i]! = true) ∧
        (∀ a ∈ loaded.toList, stored.contains a = false) := by
  unfold proveCycleReplay at h
  split at h
  · cases h
  · next hst =>
    have hstack : t0.stack = [] := by
      cases hs : t0.stack with
      | nil => rfl
      | cons _ _ => simp [hs] at hst
    exact ⟨hstack, proveCycleLoop_confirmed ops q bytes cd ga al (replayVolatileLines f) wkeys mem0 line wit _ _ _ w h⟩

/-! ## What a confirmation means -/

/-- `judge` confirms only a run that stopped at a fault of the witness thread, at the claimed
line, equal to the claim, with no choice made for undef, no approximate value, inactive lane,
undef handed to the scheduler or barrier divergence anywhere in the threadgroup. -/
theorem judge_confirmed {P : Type} (names : Array (Nat × String)) (priv : Nat → Bool)
    (c : Claim) (wit : Nat) (ths : Array (RTh P)) (notes : Array Group.Note)
    (stop : Option Group.Stop) (w : String)
    (h : judge names priv c wit ths notes stop = .confirmed w) :
    choices ths notes = none ∧ ∃ tg f, stop = some (.fault tg (some wit) c.line f) ∧
      same names priv c.expect f = true := by
  unfold judge at h
  dsimp only at h
  repeat' (first | contradiction | (split at h))
  all_goals (simp_all <;> exact ⟨_, _, ⟨rfl, rfl⟩, by assumption⟩)

end AIRLean.Check.Replay
