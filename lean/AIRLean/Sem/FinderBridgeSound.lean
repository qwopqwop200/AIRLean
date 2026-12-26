import AIRLean.Sem.MemShadowSound
import AIRLean.Sem.MonitorSound

/-!
# Soundness bridges for region may-write tables, tainting, and multi-step monitoring

Closes key tested-only bridges of `Sem/Monitor.lean` and `Sem/Shadow.lean`:

1. **Monotone tainting and coverage (`taintRange_cover`, `taintWhole_cover`,
   `taintEverything_cover`, `taintRoots_cover`, `taintDescs_cover`)**: every byte tainted by
   `taintRange`, `taintWhole`, `taintEverything`, `taintRoots`, and `taintDescs` is marked
   generated/approximate (`fGen ||| fApx`), previously tainted bytes stay tainted (`TaintMono`),
   all targets of every root and every descriptor (exact address range, raw address roots, unknown
   pointer fail-closed `taintEverything`, and non-exact/non-pointer root fail-closed fallback) are
   covered, and any flat load overlapping a `ByteTainted` byte has `bitsExact = false`
   (`byteTainted_load_inexact`).
2. **Region may-write table coverage (`regionWrites_covers_targets`, `regionWrites_covers_store`,
   `regionWrites_covers_defined_call`)**: every write target of every instruction in every block
   of a branch region `bb` appears in `FnInfo.regionWrites m f bb` with matching `ptr`, `bytes`,
   and `roots`; in particular, every store and every call to a defined function (or
   `airlean.indirect_call`, emitting `ptr = none` to trigger `taintEverything`) is covered.
3. **Multi-step `mstep` induction (`mstep_findings_prefix`, `mrun_add`, `mrun_sim_eval`,
   `mrun_findings_sound`)**: lifts single-step `MonitorSound.mstep_o` to multi-step monitored
   execution `mrun` against `Eval.run` (and any hook via `Eval.run_hook_irrelevant`), proving
   monotonicity of emitted findings and that every DEFINITE finding emitted during a multi-step
   run satisfies `Basis.Holds` and `MonitorSound.BitsHolds`.
-/

namespace AIRLean.Sem.FinderBridgeSound
open AIRLean.IR AIRLean.Sem AIRLean.Sem.Eval AIRLean.Sem.Shadow AIRLean.Sem.Rules
open AIRLean.Sem.Monitor AIRLean.Sem.MonitorSound AIRLean.Sem.MemShadowSound

private instance : LawfulBEq AId where
  eq_of_beq {a b} h := by cases a; cases b; exact congrArg AId.mk (beq_iff_eq.1 h)
  rfl {a} := by cases a; exact beq_self_eq_true _

private instance : LawfulHashable AId where
  hash_eq {_ _} h := congrArg hash (eq_of_beq h)

private theorem memShs_get?_modify (ms : MemShs) (id k : Nat)
    (f : MemSh × AddrSpace → MemSh × AddrSpace) :
    (ms.modify id f).get? k = if k = id then (ms.get? k).map f else ms.get? k := by
  unfold MemShs.get? MemShs.modify
  rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_modify]
  by_cases e : k = id
  · subst e; simp
  · have hne : (({ id := id } : AId) == { id := k }) = false := by change (id == k) = false; exact beq_false_of_ne (Ne.symm e)
    simp [e, hne]

private theorem u8_taint_has_ga (b : UInt8) :
    (((b &&& fBad) ||| (fInit ||| fGen ||| fApx)) &&& (fGen ||| fApx) != 0) = true := by
  rw [bne_iff_ne]; intro hz
  have := congrArg (fun x : UInt8 => x.toBitVec.getLsbD 1) hz; simp [fBad, fInit, fGen, fApx] at this

/-! ## Section 1: Monotone tainting (`TaintMono`) and byte coverage (`ByteTainted`) -/

/-- Byte `(id, j)` is marked generated or approximate (`fGen ||| fApx`) whenever allocation `id`
is a writable (`sp ≠ 2`) flat allocation and `j` is within its logical and backing sizes. -/
def ByteTainted (ms : MemShs) (id j : Nat) : Prop :=
  ∀ c sp, ms.get? id = some (c, sp) → sp ≠ 2 → j < c.size → j < c.st.size →
    (c.byte j &&& (fGen ||| fApx) != 0) = true

/-- Monotone tainting refinement between flat memory-shadow maps: identical allocation keys,
address spaces, logical sizes, and backing sizes; `AllFlat` preserved; every previously tainted
byte remains tainted; and every modified byte within logical size is marked tainted. -/
def TaintMono (ms ms' : MemShs) : Prop :=
  ms'.AllFlat ∧
  ∀ id, (ms.get? id = none ∧ ms'.get? id = none) ∨
    ∃ c c' sp, ms.get? id = some (c, sp) ∧ ms'.get? id = some (c', sp) ∧
      c'.size = c.size ∧ c'.st.size = c.st.size ∧
      (∀ j, (c.byte j &&& (fGen ||| fApx) != 0) = true → (c'.byte j &&& (fGen ||| fApx) != 0) = true) ∧
      (∀ j, j < c.size → c'.byte j ≠ c.byte j → (c'.byte j &&& (fGen ||| fApx) != 0) = true)

theorem taintMono_refl {ms : MemShs} (hf : ms.AllFlat) : TaintMono ms ms :=
  ⟨hf, fun id => match hg : ms.get? id with
    | none => .inl ⟨rfl, rfl⟩
    | some p => .inr ⟨p.1, p.1, p.2, rfl, rfl, rfl, rfl, fun _ h => h, fun _ _ h => absurd rfl h⟩⟩

theorem taintMono_trans {a b c : MemShs} (h1 : TaintMono a b) (h2 : TaintMono b c) : TaintMono a c := by
  refine ⟨h2.1, fun id => ?_⟩
  rcases h1.2 id with ⟨ha, hb⟩ | ⟨ca, cb, sp, ha, hb, hsz1, hst1, hmo1, hdi1⟩
  · rcases h2.2 id with ⟨_, hc⟩ | ⟨_, _, _, hb', _⟩
    · exact .inl ⟨ha, hc⟩
    · rw [hb] at hb'; cases hb'
  · rcases h2.2 id with ⟨hb', _⟩ | ⟨cb', cc, sp', hb', hc, hsz2, hst2, hmo2, hdi2⟩
    · rw [hb] at hb'; cases hb'
    · rw [hb] at hb'; cases hb'
      refine .inr ⟨ca, cc, sp, ha, hc, hsz2.trans hsz1, hst2.trans hst1,
        fun j hj => hmo2 j (hmo1 j hj), fun j hj hne => ?_⟩
      by_cases hmid : cb.byte j = ca.byte j
      · exact hdi2 j (hsz1.symm ▸ hj) (hmid ▸ hne)
      · exact hmo2 j (hdi1 j hj hmid)

theorem taintMono_preserves_byteTainted {ms ms' : MemShs} (h : TaintMono ms ms')
    {id j : Nat} (hb : ByteTainted ms id j) : ByteTainted ms' id j := by
  intro c' sp hg' hsp hj1 hj2
  rcases h.2 id with ⟨_, hnone⟩ | ⟨c, _, _, hg, hg'', hsz, hst, hmo, _⟩
  · rw [hg'] at hnone; cases hnone
  · rw [hg'] at hg''; cases hg''; exact hmo j (hb c sp hg hsp (by omega) (by omega))

/-- Any flat load overlapping a `ByteTainted` byte has `bitsExact = false`. -/
theorem byteTainted_load_inexact {ms : MemShs} (hf : ms.AllFlat) {id : Nat} {c : MemSh}
    {sp : AddrSpace} (hg : ms.get? id = some (c, sp)) (hsp : sp ≠ 2)
    {j lo len line : Nat} {int : Bool}
    (ht : ByteTainted ms id j) (hj1 : j < c.size) (hj2 : j < c.st.size)
    (hlo : lo ≤ j) (hhi : j < lo + len) :
    (c.load lo len line int).bitsExact = false := by
  cases hbe : (c.load lo len line int).bitsExact with
  | false => rfl
  | true =>
    exfalso
    have hclean := (memSh_load_bitsExact (hf id c sp hg) hbe).1 j hlo hhi
    have hdirty := ht c sp hg hsp hj1 hj2; simp only [beq_iff_eq] at hclean; simp [hclean] at hdirty

/-- Unified soundness and byte-coverage proof for `ms.modify id (fun (s, as) => (s.taint (offOf s) (nOf s), as))`. -/
private theorem modify_taint_cover {ms : MemShs} (hf : ms.AllFlat) (id : Nat)
    (offOf nOf : MemSh → Nat) :
    let ms' := ms.modify id fun (s, as) => (s.taint (offOf s) (nOf s), as)
    TaintMono ms ms' ∧
    ∀ c0 sp0, ms.get? id = some (c0, sp0) →
      ∀ j, offOf c0 ≤ j → j < offOf c0 + nOf c0 → ByteTainted ms' id j := by
  intro ms'
  cases hg : ms.get? id with
  | none =>
    have hget : ∀ k, ms'.get? k = ms.get? k := fun k => by
      dsimp only [ms']; rw [memShs_get?_modify]; split <;> simp_all
    refine ⟨⟨fun k c sp hk => hf k c sp (by rwa [hget] at hk), fun k => ?_⟩, fun _ _ h => by cases h⟩
    rw [hget]; cases ms.get? k with
    | none => exact .inl ⟨rfl, rfl⟩
    | some q => exact .inr ⟨q.1, q.1, q.2, rfl, rfl, rfl, rfl, fun _ h => h, fun _ _ h => absurd rfl h⟩
  | some p =>
    obtain ⟨c0, sp0⟩ := p
    obtain ⟨hft, hszt, hstt, hbt⟩ := memSh_taint_byte (hf id c0 sp0 hg) (offOf c0) (nOf c0)
    have hflat : ms'.AllFlat := fun k c' sp' hk => by
      dsimp only [ms'] at hk; rw [memShs_get?_modify] at hk
      by_cases e : k = id
      · subst e; rw [ite_eq_left rfl, hg] at hk; cases hk; exact hft
      · rw [ite_eq_right e] at hk; exact hf k c' sp' hk
    refine ⟨⟨hflat, fun k => ?_⟩, fun c1 sp1 h1 j hj1 hj2 c' sp' hget _ hjsz hjst => ?_⟩
    · dsimp only [ms']; rw [memShs_get?_modify]
      by_cases e : k = id
      · subst e; rw [ite_eq_left rfl, hg]
        refine .inr ⟨c0, c0.taint (offOf c0) (nOf c0), sp0, rfl, rfl, hszt, hstt, fun j hga => ?_, fun j _ hne' => ?_⟩
        · rw [hbt j]; split; exact u8_taint_has_ga _; exact hga
        · rw [hbt j] at hne' ⊢; split at hne'
          · next hr => rw [ite_eq_left hr]; exact u8_taint_has_ga _
          · exact absurd rfl hne'
      · rw [ite_eq_right e]; cases ms.get? k with
        | none => exact .inl ⟨rfl, rfl⟩
        | some q => exact .inr ⟨q.1, q.1, q.2, rfl, rfl, rfl, rfl, fun _ h => h, fun _ _ h => absurd rfl h⟩
    · cases h1; dsimp only [ms'] at hget; rw [memShs_get?_modify, ite_eq_left rfl, hg] at hget; cases hget
      rw [hszt] at hjsz; rw [hstt] at hjst; rw [hbt j, ite_eq_left (by omega)]; exact u8_taint_has_ga _

/-- **Soundness and coverage of `taintRange`.** Preserves `TaintMono` and marks every byte in
`[off, off + n)` of allocation `id` as `ByteTainted`. -/
theorem taintRange_cover {ms : MemShs} (hf : ms.AllFlat) (id off n : Nat) :
    TaintMono ms (taintRange ms id off n) ∧
    ∀ j, off ≤ j → j < off + n → ByteTainted (taintRange ms id off n) id j := by
  unfold taintRange
  cases hg : ms.get? id with
  | none => exact ⟨taintMono_refl hf, fun _ _ _ _ _ hget => by rw [hg] at hget; cases hget⟩
  | some p =>
    obtain ⟨c0, sp0⟩ := p; by_cases hro : (sp0 == 2) = true
    · simp only [hro, ↓reduceIte]
      exact ⟨taintMono_refl hf, fun _ _ _ _ _ hget hne => by rw [hg] at hget; cases hget; exact absurd (beq_iff_eq.1 hro) hne⟩
    · simp only [hro, Bool.false_eq_true, ↓reduceIte]
      have ⟨hm, hc⟩ := modify_taint_cover hf id (fun _ => off) (fun _ => n)
      exact ⟨hm, hc c0 sp0 hg⟩

private theorem modify_taintAll_step {ms : MemShs} (hf : ms.AllFlat) (id : Nat) :
    TaintMono ms (ms.modify id fun (s, as) => (s.taintAll, as)) ∧
    ∀ j, ByteTainted (ms.modify id fun (s, as) => (s.taintAll, as)) id j := by
  have ⟨hm, hc⟩ := modify_taint_cover hf id (fun _ => 0) MemSh.size
  refine ⟨hm, fun j c sp hget hne hjsz hjst => ?_⟩
  cases hg : ms.get? id with
  | none => rw [memShs_get?_modify, ite_eq_left rfl, hg] at hget; cases hget
  | some p =>
    rw [memShs_get?_modify, ite_eq_left rfl, hg] at hget; cases hget
    have ⟨_, hszt, _, _⟩ := memSh_taint_byte (hf id p.1 p.2 hg) 0 p.1.size
    rw [MemSh.taintAll, hszt] at hjsz
    exact hc p.1 p.2 hg j (Nat.zero_le _) (by omega) _ p.2 (by rw [memShs_get?_modify, ite_eq_left rfl, hg]; rfl) hne (by rw [MemSh.taintAll, hszt]; exact hjsz) hjst

/-- **Soundness and coverage of `taintWhole`.** Preserves `TaintMono` and marks every byte of
allocation `id` as `ByteTainted`. -/
theorem taintWhole_cover {ms : MemShs} (hf : ms.AllFlat) (id : Nat) :
    TaintMono ms (taintWhole ms id).1 ∧ ∀ j, ByteTainted (taintWhole ms id).1 id j := by
  unfold taintWhole
  cases hg : ms.get? id with
  | none => exact ⟨taintMono_refl hf, fun _ _ _ hget => by rw [hg] at hget; cases hget⟩
  | some p =>
    obtain ⟨c0, sp0⟩ := p; by_cases hskip : (sp0 == 2 || c0.size == 0) = true
    · simp only [hskip, ↓reduceIte]
      refine ⟨taintMono_refl hf, fun j c sp hget hne hjsz _ => ?_⟩
      rw [hg] at hget; cases hget; simp only [Bool.or_eq_true, beq_iff_eq] at hskip
      rcases hskip with h2 | h0; exact absurd h2 hne; omega
    · simp only [hskip, Bool.false_eq_true, ↓reduceIte]; exact modify_taintAll_step hf id

private theorem foldl_collect_writable (xs : List (AId × (MemSh × AddrSpace))) (acc : Array Nat) :
    ∀ k, (k ∈ acc ∨ ∃ c sp, (⟨k⟩, (c, sp)) ∈ xs ∧ sp ≠ 2) →
      k ∈ xs.foldl (fun acc kv => if kv.2.2 == 2 then acc else acc.push kv.1.id) acc := by
  induction xs generalizing acc with
  | nil => exact fun _ hk => hk.elim id fun ⟨_, _, hm, _⟩ => nomatch hm
  | cons kv tl ih =>
    intro k hk; simp only [List.foldl_cons]; apply ih
    rcases hk with hacc | ⟨c, sp, hm, hne⟩
    · left; split; exact hacc; exact Array.mem_push.2 (.inl hacc)
    · rcases List.mem_cons.1 hm with rfl | htl
      · left; simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]; exact Array.mem_push.2 (.inr rfl)
      · exact .inr ⟨c, sp, htl, hne⟩

private theorem foldl_taintAll_cover (ids : List Nat) (cur : MemShs) (hf : cur.AllFlat) :
    let res := ids.foldl (fun acc id => acc.modify id fun (s, as) => (s.taintAll, as)) cur
    TaintMono cur res ∧ ∀ id ∈ ids, ∀ j, ByteTainted res id j := by
  induction ids generalizing cur with
  | nil => exact ⟨taintMono_refl hf, fun _ hm => nomatch hm⟩
  | cons id0 tl ih =>
    simp only [List.foldl_cons]
    obtain ⟨hm1, hbt1⟩ := modify_taintAll_step hf id0; obtain ⟨hm2, hbt2⟩ := ih _ hm1.1
    exact ⟨taintMono_trans hm1 hm2, fun id hm j =>
      (List.mem_cons.1 hm).elim (· ▸ taintMono_preserves_byteTainted hm2 (hbt1 j)) (fun htl => hbt2 id htl j)⟩

/-- **Soundness and coverage of `taintEverything`.** Preserves `TaintMono` and marks every
writable byte of every allocation as `ByteTainted`. -/
theorem taintEverything_cover {ms : MemShs} (hf : ms.AllFlat) :
    TaintMono ms (taintEverything ms) ∧ ∀ id j, ByteTainted (taintEverything ms) id j := by
  unfold taintEverything; dsimp only; rw [← Array.foldl_toList]
  let ids := ms.fold (fun acc id (_, as) => if as == 2 then acc else acc.push id) #[]
  obtain ⟨hmono, hcov⟩ := foldl_taintAll_cover ids.toList ms hf
  refine ⟨hmono, fun id j c' sp' hg' hsp hj1 hj2 => ?_⟩
  rcases hmono.2 id with ⟨_, hnone⟩ | ⟨c, _, _, hg, hg'', _, _, _, _⟩
  · rw [hg'] at hnone; cases hnone
  · rw [hg'] at hg''; cases hg''
    have hmem : (⟨id⟩, (c, sp')) ∈ ms.m.toList := by
      rw [Std.HashMap.mem_toList_iff_getElem?_eq_some, ← Std.HashMap.get?_eq_getElem?]; exact hg
    have hid_in : id ∈ ids := by
      unfold ids MemShs.fold; rw [Std.HashMap.fold_eq_foldl_toList]
      exact foldl_collect_writable ms.m.toList #[] id (.inr ⟨c, sp', hmem, hsp⟩)
    exact hcov id (Array.mem_toList_iff.2 hid_in) j c' sp' hg' hsp hj1 hj2

/-! ## Section 2: `taintRoots` and `taintDescs` soundness and coverage -/

/-- Value and shadow resolved for a pointer root `r`. -/
def rootValSh {σ : Type} (env : Env σ) (regs : Array Val) (sh : Array Shd) : Root → Val × Shd
  | .param i => (regs.getD (i + 1) unset, sh.getD (i + 1) .exact)
  | .global g => ((env.global? g).getD unset, .exact)

/-- Coverage postcondition for `taintRoots`: when `roots = none`, every writable byte is tainted;
when `roots = some rs`, every pointer target of every root in `rs` is tainted, and any non-pointer
or non-exact root causes every writable byte to be tainted. -/
def RootsCovered {σ : Type} (env : Env σ) (regs : Array Val) (sh : Array Shd)
    (roots : Option (Array Root)) (ms' : MemShs) : Prop :=
  match roots with
  | none => ∀ id j, ByteTainted ms' id j
  | some rs =>
    (∀ r ∈ rs, ∀ q, ptrOf? (rootValSh env regs sh r).1 = some q → ∀ j, ByteTainted ms' q.alloc j) ∧
    ((∃ r ∈ rs, (ptrOf? (rootValSh env regs sh r).1).isNone ∨ (rootValSh env regs sh r).2.isExact = false) →
      ∀ id j, ByteTainted ms' id j)

theorem taintMono_preserves_rootsCovered {σ : Type} (env : Env σ) (regs : Array Val) (sh : Array Shd)
    {roots : Option (Array Root)} {a b : MemShs} (hm : TaintMono a b)
    (hc : RootsCovered env regs sh roots a) : RootsCovered env regs sh roots b := by
  cases roots with
  | none => exact fun id j => taintMono_preserves_byteTainted hm (hc id j)
  | some _ => exact ⟨fun r hr q hq j => taintMono_preserves_byteTainted hm (hc.1 r hr q hq j),
      fun hex id j => taintMono_preserves_byteTainted hm (hc.2 hex id j)⟩

/-- **Soundness and coverage of `taintRoots`.** Preserves `TaintMono` and satisfies
`RootsCovered` (covering every allocation reachable from `roots`, and failing closed via
`taintEverything` whenever `roots = none` or any root is non-pointer or non-exact). -/
theorem taintRoots_cover {σ : Type} (env : Env σ) (regs : Array Val) (sh : Array Shd)
    {ms : MemShs} (hf : ms.AllFlat) (roots : Option (Array Root)) :
    TaintMono ms (taintRoots env regs sh ms roots).1 ∧
    RootsCovered env regs sh roots (taintRoots env regs sh ms roots).1 := by
  unfold taintRoots
  cases roots with
  | none => exact taintEverything_cover hf
  | some rs =>
    dsimp only; rw [← Array.forIn_toList]
    let step : Root → Option (MemShs × UInt8) × MemShs × UInt8 → Id (ForInStep (Option (MemShs × UInt8) × MemShs × UInt8)) :=
      fun r s =>
        let vs := rootValSh env regs sh r
        match ptrOf? vs.1 with
        | some q => if vs.2.isExact then .yield (none, (taintWhole s.2.1 q.alloc).1, max s.2.2 (taintWhole s.2.1 q.alloc).2)
            else .done (some (taintEverything s.2.1, 2), s.2.1, s.2.2)
        | none => .done (some (taintEverything s.2.1, 2), s.2.1, s.2.2)
    have hstep : ∀ (xs : List Root) (cur : MemShs) (l : UInt8), cur.AllFlat →
        let s := forIn (m := Id) xs (none, cur, l) step
        let res := (s.1.getD (s.2.1, s.2.2)).1
        TaintMono cur res ∧
        (∀ r ∈ xs, ∀ q, ptrOf? (rootValSh env regs sh r).1 = some q → ∀ j, ByteTainted res q.alloc j) ∧
        ((∃ r ∈ xs, (ptrOf? (rootValSh env regs sh r).1).isNone ∨ (rootValSh env regs sh r).2.isExact = false) →
          ∀ id j, ByteTainted res id j) := by
      intro xs; induction xs with
      | nil => exact fun _ _ hfc => ⟨taintMono_refl hfc, (fun _ hm => by cases hm), (fun ⟨_, hm, _⟩ => by cases hm)⟩
      | cons r tl ih =>
        intro cur l hfc; dsimp only; rw [List.forIn_cons]; simp only [Bind.bind, Pure.pure]
        change let s := match step r (none, cur, l) with | .done b => b | .yield b => forIn (m := Id) tl b step; _
        dsimp only [step]
        cases hptr : ptrOf? (rootValSh env regs sh r).1 with
        | none =>
          simp only [Option.getD_some]; obtain ⟨hm, hcov⟩ := taintEverything_cover hfc
          exact ⟨hm, fun _ _ q _ j => hcov q.alloc j, fun _ => hcov⟩
        | some q =>
          cases hex : (rootValSh env regs sh r).2.isExact with
          | false =>
            simp only [Bool.false_eq_true, ite_false, Option.getD_some]; obtain ⟨hm, hcov⟩ := taintEverything_cover hfc
            exact ⟨hm, fun _ _ q' _ j => hcov q'.alloc j, fun _ => hcov⟩
          | true =>
            simp only [ite_true]
            obtain ⟨hm1, hbt1⟩ := taintWhole_cover hfc q.alloc
            obtain ⟨hm2, hcov2, hfail2⟩ := ih (taintWhole cur q.alloc).1 (max l (taintWhole cur q.alloc).2) hm1.1
            refine ⟨taintMono_trans hm1 hm2, fun r' hr' q' hq' j => ?_, fun ⟨r', hr', hbad⟩ => ?_⟩
            · rcases List.mem_cons.1 hr' with rfl | htl
              · rw [hptr] at hq'; cases hq'; exact taintMono_preserves_byteTainted hm2 (hbt1 j)
              · exact hcov2 r' htl q' hq' j
            · rcases List.mem_cons.1 hr' with rfl | htl
              · rcases hbad with hn | hf' <;> simp [hptr, hex] at *
              · exact hfail2 ⟨r', htl, hbad⟩
    obtain ⟨hm, hcov, hfail⟩ := hstep rs.toList ms 0 hf
    exact ⟨hm, fun r hr => hcov r (Array.mem_toList_iff.2 hr), fun ⟨r, hr, hb⟩ => hfail ⟨r, Array.mem_toList_iff.2 hr, hb⟩⟩

/-- Coverage postcondition for a single region may-write descriptor `d`:
- exact non-raw target `(q, n)`: every in-range byte `j` with `q.off ≤ j < q.off + n` is tainted;
- exact raw target (`q.alloc = 0`) or non-exact descriptor with `d.ptr = some _`: `d.roots` is covered;
- unknown target (`d.ptr = none`, e.g. defined callee or indirect call): every writable byte is tainted. -/
def DescCovered {σ : Type} (env : Env σ) (mf : MFn) (regs : Array Val) (sh : Array Shd)
    (scratch : Array Nat → Option (Array Val)) (d : Desc) (ms' : MemShs) : Prop :=
  match descExact env mf regs sh scratch d with
  | some (q, n) =>
    if q.alloc == 0 then RootsCovered env regs sh d.roots ms'
    else ∀ j : Nat, q.off ≤ (j : Int) → (j : Int) < q.off + n → ByteTainted ms' q.alloc j
  | none =>
    match d.ptr with
    | none => ∀ id j, ByteTainted ms' id j
    | some _ => RootsCovered env regs sh d.roots ms'

private theorem descCovered_of_all {σ : Type} (env : Env σ) (mf : MFn) (regs : Array Val)
    (sh : Array Shd) (scratch : Array Nat → Option (Array Val)) (d : Desc) {ms' : MemShs}
    (hall : ∀ id j, ByteTainted ms' id j) : DescCovered env mf regs sh scratch d ms' := by
  have hroots : RootsCovered env regs sh d.roots ms' := by
    cases d.roots with | none => exact hall | some _ => exact ⟨fun _ _ q' _ j => hall q'.alloc j, fun _ => hall⟩
  unfold DescCovered; cases descExact env mf regs sh scratch d with
  | some p => dsimp only; split; exact hroots; exact fun j _ _ => hall p.1.alloc j
  | none => cases d.ptr with | none => exact hall | some _ => exact hroots

/-- **Soundness and coverage of `taintDescs`.** Entering a tainted branch region preserves
`TaintMono` and covers every descriptor `d ∈ ds` (`DescCovered`): exact targets taint their full
in-bounds byte span `[q.off, q.off + n)`, raw/inexact targets cover all allocations of `d.roots`,
and unknown targets (`d.ptr = none`) fail closed by tainting every writable allocation. -/
theorem taintDescs_cover {σ : Type} (env : Env σ) (mf : MFn) (regs : Array Val) (sh : Array Shd)
    {ms : MemShs} (hf : ms.AllFlat) (ds : Array Desc)
    (scratch : Array Nat → Option (Array Val)) :
    TaintMono ms (taintDescs env mf regs sh ms ds scratch).1 ∧
    ∀ d ∈ ds, DescCovered env mf regs sh scratch d (taintDescs env mf regs sh ms ds scratch).1 := by
  unfold taintDescs; dsimp only; rw [← Array.forIn_toList]
  let step : Desc → Option (MemShs × UInt8) × MemShs × UInt8 → Id (ForInStep (Option (MemShs × UInt8) × MemShs × UInt8)) :=
    fun d s => match descExact env mf regs sh scratch d with
      | some (q, n) =>
        if q.alloc == 0 then let r := taintRoots env regs sh s.2.1 d.roots; .yield (none, r.1, max s.2.2 r.2)
        else if 0 ≤ q.off then .yield (none, taintRange s.2.1 q.alloc q.off.toNat n, s.2.2)
        else if 0 < q.off + n then .yield (none, taintRange s.2.1 q.alloc 0 (q.off + n).toNat, s.2.2)
        else .yield (none, s.2.1, s.2.2)
      | none => match d.ptr with
        | none => .done (some (taintEverything s.2.1, 2), s.2.1, s.2.2)
        | some _ => let r := taintRoots env regs sh s.2.1 d.roots; .yield (none, r.1, max s.2.2 r.2)
  have hstep : ∀ (xs : List Desc) (cur : MemShs) (l : UInt8), cur.AllFlat →
      let s := forIn (m := Id) xs (none, cur, l) step
      let res := (s.1.getD (s.2.1, s.2.2)).1
      TaintMono cur res ∧ ∀ d ∈ xs, DescCovered env mf regs sh scratch d res := by
    intro xs; induction xs with
    | nil => exact fun _ _ hfc => ⟨taintMono_refl hfc, fun _ hm => nomatch hm⟩
    | cons d tl ih =>
      intro cur l hfc; dsimp only; rw [List.forIn_cons]; simp only [Bind.bind, Pure.pure]
      change let s := match step d (none, cur, l) with | .done b => b | .yield b => forIn (m := Id) tl b step; _
      have hyield : ∀ {cur1 : MemShs} {l1 : UInt8} (hm1 : TaintMono cur cur1),
          (∀ {res : MemShs}, TaintMono cur1 res → DescCovered env mf regs sh scratch d res) →
          let s := forIn (m := Id) tl (none, cur1, l1) step
          let res := (s.1.getD (s.2.1, s.2.2)).1
          TaintMono cur res ∧ ∀ d' ∈ d :: tl, DescCovered env mf regs sh scratch d' res := fun hm1 hcovd => by
        obtain ⟨hm2, hcov2⟩ := ih _ _ hm1.1
        exact ⟨taintMono_trans hm1 hm2, fun d' hd' => (List.mem_cons.1 hd').elim (· ▸ hcovd hm2) (hcov2 d')⟩
      dsimp only [step]
      cases hde : descExact env mf regs sh scratch d with
      | some p =>
        rcases p with ⟨q, n⟩; by_cases hraw : (q.alloc == 0) = true
        · simp only [hraw, ↓reduceIte]
          obtain ⟨hm1, hrc1⟩ := taintRoots_cover env regs sh hfc d.roots
          exact hyield hm1 fun hm2 => by unfold DescCovered; rw [hde]; simp only [hraw, ↓reduceIte]; exact taintMono_preserves_rootsCovered env regs sh hm2 hrc1
        · simp only [hraw, Bool.false_eq_true, ↓reduceIte]
          by_cases hnn : 0 ≤ q.off
          · simp only [hnn, ↓reduceIte]
            obtain ⟨hm1, htr1⟩ := taintRange_cover hfc q.alloc q.off.toNat n
            exact hyield hm1 fun hm2 => by unfold DescCovered; rw [hde]; simp only [hraw, Bool.false_eq_true, ↓reduceIte]; exact fun j h1 h2 => taintMono_preserves_byteTainted hm2 (htr1 j (by omega) (by omega))
          · simp only [hnn, ↓reduceIte]; by_cases hpos : 0 < q.off + n
            · simp only [hpos, ↓reduceIte]
              obtain ⟨hm1, htr1⟩ := taintRange_cover hfc q.alloc 0 (q.off + n).toNat
              exact hyield hm1 fun hm2 => by unfold DescCovered; rw [hde]; simp only [hraw, Bool.false_eq_true, ↓reduceIte]; exact fun j h1 h2 => taintMono_preserves_byteTainted hm2 (htr1 j (by omega) (by omega))
            · simp only [hpos, ↓reduceIte]
              exact hyield (taintMono_refl hfc) fun _ => by unfold DescCovered; rw [hde]; simp only [hraw, Bool.false_eq_true, ↓reduceIte]; intro j h1 h2; omega
      | none =>
        cases hptr : d.ptr with
        | none =>
          simp only [Option.getD_some]; obtain ⟨hm, hall⟩ := taintEverything_cover hfc
          exact ⟨hm, fun d' _ => descCovered_of_all env mf regs sh scratch d' hall⟩
        | some _ =>
          obtain ⟨hm1, hrc1⟩ := taintRoots_cover env regs sh hfc d.roots
          exact hyield hm1 fun hm2 => by unfold DescCovered; rw [hde, hptr]; exact taintMono_preserves_rootsCovered env regs sh hm2 hrc1
  obtain ⟨hm, hcov⟩ := hstep ds.toList ms 0 hf
  exact ⟨hm, fun d hd => hcov d (Array.mem_toList_iff.2 hd)⟩

/-! ## Section 3: `FnInfo.regionWrites` coverage -/

private theorem list_forIn'_yield_mem {α γ : Type} (l : List α) (init : Array γ)
    (f : (a : α) → a ∈ l → Array γ → Array γ)
    (hmono : ∀ a (ha : a ∈ l) (acc : Array γ) (y : γ), y ∈ acc → y ∈ f a ha acc) :
    (∀ y, y ∈ init → y ∈ Id.run (forIn' (m := Id) l init (fun a ha s => pure (ForInStep.yield (f a ha s))))) ∧
    (∀ a (ha : a ∈ l) (P : γ → Prop), (∀ acc, ∃ d ∈ f a ha acc, P d) →
      ∃ d ∈ Id.run (forIn' (m := Id) l init (fun a ha s => pure (ForInStep.yield (f a ha s)))), P d) := by
  induction l generalizing init with
  | nil => exact ⟨fun _ hy => hy, fun _ ha => nomatch ha⟩
  | cons a tl ih =>
    simp only [List.forIn'_cons, pure, bind, Id.run]
    have hrec := ih (f a List.mem_cons_self init) (fun a' ha' => f a' (List.mem_cons_of_mem _ ha'))
      (fun a' ha' => hmono a' (List.mem_cons_of_mem _ ha'))
    refine ⟨fun y hy => hrec.1 y (hmono a List.mem_cons_self init y hy), fun a' ha' P hex => ?_⟩
    rcases List.mem_cons.1 ha' with rfl | htl
    · obtain ⟨d, hd, hP⟩ := hex init; exact ⟨d, hrec.1 d hd, hP⟩
    · exact hrec.2 a' htl P hex

private theorem list_forIn_yield_mem {α γ : Type} (l : List α) (init : Array γ)
    (f : α → Array γ → Array γ)
    (hmono : ∀ a ∈ l, ∀ (acc : Array γ) (y : γ), y ∈ acc → y ∈ f a acc) :
    (∀ y, y ∈ init → y ∈ Id.run (forIn (m := Id) l init (fun a s => pure (ForInStep.yield (f a s))))) ∧
    (∀ a ∈ l, ∀ (P : γ → Prop), (∀ acc, ∃ d ∈ f a acc, P d) →
      ∃ d ∈ Id.run (forIn (m := Id) l init (fun a s => pure (ForInStep.yield (f a s)))), P d) := by
  have heq : ∀ (xs : List α) (acc : Array γ),
      forIn (m := Id) xs acc (fun a s => pure (ForInStep.yield (f a s))) =
      forIn' (m := Id) xs acc (fun a _ s => pure (ForInStep.yield (f a s))) := fun xs => by
    induction xs with | nil => intro _; rfl | cons _ _ ih => intro _; simp only [List.forIn_cons, List.forIn'_cons, bind, pure]; exact ih _
  have h := list_forIn'_yield_mem l init (fun a _ => f a) hmono
  simp only [Id.run] at h ⊢; rw [heq]; exact h

private theorem array_forIn_yield_mem {α γ : Type} (xs : Array α) (init : Array γ)
    (f : α → Array γ → Array γ)
    (hmono : ∀ a ∈ xs, ∀ (acc : Array γ) (y : γ), y ∈ acc → y ∈ f a acc) :
    (∀ y, y ∈ init → y ∈ Id.run (forIn (m := Id) xs init (fun a s => pure (ForInStep.yield (f a s))))) ∧
    (∀ a ∈ xs, ∀ (P : γ → Prop), (∀ acc, ∃ d ∈ f a acc, P d) →
      ∃ d ∈ Id.run (forIn (m := Id) xs init (fun a s => pure (ForInStep.yield (f a s)))), P d) := by
  rw [← Array.forIn_toList]
  have h := list_forIn_yield_mem xs.toList init f (fun a ha => hmono a (Array.mem_toList_iff.1 ha))
  exact ⟨h.1, fun a ha P hex => h.2 a (Array.mem_toList_iff.2 ha) P hex⟩

/-- **Soundness/completeness of `FnInfo.regionWrites` with respect to `writeTargets`.**
Every write target `(p, n) ∈ writeTargets m ins` of every instruction `ins` in every block `x`
of branch region `bb` is represented in `fi.regionWrites m f bb` by a descriptor carrying the
exact same `ptr`, `bytes`, and `roots`. -/
theorem regionWrites_covers_targets (fi : FnInfo) (m : Module) (f : Function) (bb : Nat)
    {x : Nat} (hx : x < (fi.regions[bb]!).1.size) (hin : (fi.regions[bb]!).1[x] = true)
    {ins : Instr} (hins : ins ∈ f.blocks[x]!.instrs)
    {p : Option Value} {n : Option Nat} (ht : (p, n) ∈ writeTargets m ins) :
    ∃ d ∈ fi.regionWrites m f bb,
      d.ptr = p ∧ d.bytes = n ∧ d.roots = p.bind (fi.rootsOf f.params.length) := by
  let inR := (fi.regions[bb]!).1; let rr := fi.regionRegs bb; let np := f.params.length
  let defs : Std.HashMap Nat Op := Id.run do
    let mut defs : Std.HashMap Nat Op := {}
    for h : y in [0:inR.size] do
      if inR[y] then
        for i in f.blocks[y]!.instrs do
          if let some r := i.res.bind fi.regs.get? then defs := defs.insert r i.op
    return defs
  let mkDesc : Option Value × Option Nat → Desc := fun pn =>
    let d : Desc := { ptr := pn.1, bytes := pn.2, exactOK := false, roots := pn.1.bind (fi.rootsOf np) }
    match pn.1 with
    | some v => match fi.reg? v with
      | some r => if !rr.contains r then { d with exactOK := true } else
        match fi.chain defs rr v with
        | some (chain, leaves) => { d with exactOK := true, chain, leaves }
        | none => d
      | none => { d with exactOK := true }
    | none => d
  have hmk : ∀ pn, (mkDesc pn).ptr = pn.1 ∧ (mkDesc pn).bytes = pn.2 ∧ (mkDesc pn).roots = pn.1.bind (fi.rootsOf np) := fun ⟨p0, n0⟩ => by
    dsimp only [mkDesc]; cases p0 with
    | none => exact ⟨rfl, rfl, rfl⟩
    | some v =>
      dsimp only; cases fi.reg? v with
      | none => exact ⟨rfl, rfl, rfl⟩
      | some r =>
        dsimp only; split
        · exact ⟨rfl, rfl, rfl⟩
        · cases fi.chain defs rr v <;> exact ⟨rfl, rfl, rfl⟩
  let inner : Instr → Array Desc → Array Desc := fun i out =>
    Id.run (forIn (m := Id) (writeTargets m i) out fun pn out => pure (ForInStep.yield (out.push (mkDesc pn))))
  have hinner_mono : ∀ i acc y, y ∈ acc → y ∈ inner i acc := fun i acc y hy =>
    (list_forIn_yield_mem (writeTargets m i) acc (fun pn out => out.push (mkDesc pn))
      (fun _ _ _ _ hy => Array.mem_push.2 (.inl hy))).1 y hy
  let mid : (y : Nat) → y ∈ [0:inR.size] → Array Desc → Array Desc := fun y h out =>
    if inR[y]'(h.upper) then Id.run (forIn (m := Id) f.blocks[y]!.instrs out fun i out => pure (ForInStep.yield (inner i out))) else out
  have hmid_mono : ∀ y hy acc d, d ∈ acc → d ∈ mid y hy acc := fun y hy acc d hd => by
    dsimp only [mid]; split
    · exact (array_forIn_yield_mem f.blocks[y]!.instrs acc inner (fun i _ => hinner_mono i)).1 d hd
    · exact hd
  have hrw : fi.regionWrites m f bb =
      Id.run (forIn' (m := Id) [0:inR.size] #[] fun y h out => pure (ForInStep.yield (mid y h out))) := by
    unfold FnInfo.regionWrites; dsimp only [Id.run, pure, bind, mid, inner, mkDesc, defs, inR, rr, np]
    congr 1; funext y h out
    by_cases hc : (fi.regions[bb]!).1[y]'(h.upper) = true
    · simp only [hc, ↓reduceIte]; rfl
    · simp [hc]
  rw [hrw, Std.Legacy.Range.forIn'_eq_forIn'_range']
  have hmemx : x ∈ List.range' ([0:inR.size] : Std.Legacy.Range).start
      ([0:inR.size] : Std.Legacy.Range).size ([0:inR.size] : Std.Legacy.Range).step := by
    rw [show ([0:inR.size] : Std.Legacy.Range).size = inR.size by simp [Std.Legacy.Range.size]]
    exact List.mem_range'.2 ⟨x, hx, by simp⟩
  refine (list_forIn'_yield_mem _ #[] (fun a ha acc => mid a (Std.Legacy.Range.mem_of_mem_range' ha) acc)
    (fun a ha => hmid_mono a (Std.Legacy.Range.mem_of_mem_range' ha))).2 x hmemx _ fun acc => ?_
  dsimp only [mid]; simp only [show inR[x] = true from hin, ↓reduceIte]
  refine (array_forIn_yield_mem f.blocks[x]!.instrs acc inner (fun i _ => hinner_mono i)).2 ins hins _ fun acc' => ?_
  exact (list_forIn_yield_mem (writeTargets m ins) acc' (fun pn out => out.push (mkDesc pn))
    (fun _ _ _ _ hd => Array.mem_push.2 (.inl hd))).2 (p, n) ht _ fun _ => ⟨mkDesc (p, n), Array.mem_push.2 (.inr rfl), hmk (p, n)⟩

/-- Every `.store` instruction in a block of region `bb` is covered by `FnInfo.regionWrites`. -/
theorem regionWrites_covers_store (fi : FnInfo) (m : Module) (f : Function) (bb : Nat)
    {x : Nat} (hx : x < (fi.regions[bb]!).1.size) (hin : (fi.regions[bb]!).1[x] = true)
    {ins : Instr} (hins : ins ∈ f.blocks[x]!.instrs)
    {v p : Value} {al : Nat} (hop : ins.op = .store v p al) :
    ∃ d ∈ fi.regionWrites m f bb,
      d.ptr = some p ∧ d.bytes = tySize? (m.resolve (Shadow.valTy v)) ∧
      d.roots = fi.rootsOf f.params.length p := by
  simpa [Option.bind] using regionWrites_covers_targets fi m f bb hx hin hins
    (show (some p, tySize? (m.resolve (Shadow.valTy v))) ∈ writeTargets m ins by simp [writeTargets, hop])

/-- Every call to a defined function (or `airlean.indirect_call`) in a block of region `bb`
produces an unknown-pointer (`d.ptr = none`) descriptor in `FnInfo.regionWrites`, causing
`taintDescs` to taint every writable allocation. -/
theorem regionWrites_covers_defined_call (fi : FnInfo) (m : Module) (f : Function) (bb : Nat)
    {x : Nat} (hx : x < (fi.regions[bb]!).1.size) (hin : (fi.regions[bb]!).1[x] = true)
    {ins : Instr} (hins : ins ∈ f.blocks[x]!.instrs)
    {callee : String} {ty : Ty} {args : List Value} {fl : List String}
    (hop : ins.op = .call callee ty args fl)
    (hdef : (m.function? callee).any (!·.isDecl) = true ∨ callee = "airlean.indirect_call") :
    ∃ d ∈ fi.regionWrites m f bb, d.ptr = none ∧ d.bytes = none ∧ d.roots = none := by
  have hcond : ((m.function? callee).any (!·.isDecl) || callee == "airlean.indirect_call") = true := by
    simp only [Bool.or_eq_true, beq_iff_eq]; exact hdef
  simpa [Option.bind] using regionWrites_covers_targets fi m f bb hx hin hins
    (show ((none : Option Value), (none : Option Nat)) ∈ writeTargets m ins by simp [writeTargets, hop, hcond])

/-! ## Section 4: Multi-step `mstep` inductive bridge (`mrun`) -/

/-- Multi-step monitored execution: iterates `mstep` up to `fuel` steps, stopping at the first
`.stop` outcome (matching `Eval.run`). -/
def mrun {σ : Type} (env : Env σ) (ops : Ops σ) (p : Prog) (mp : MProg) :
    Nat → Thread → σ → TSh → MemShs → Array Finding → MRes σ
  | 0, t, m, ts, ms, out => ⟨.next t m (), ts, ms, out⟩
  | fuel + 1, t, m, ts, ms, out =>
    let r := mstep env ops p mp t m ts ms out
    match r.o with
    | .next t' m' _ => mrun env ops p mp fuel t' m' r.ts r.ms r.out
    | .stop .. => r

private theorem prefix_push {α : Type} (a : Array α) (x : α) : a.toList <+: (a.push x).toList := by
  rw [Array.toList_push]; exact List.prefix_append _ _

private theorem prefix_append_arr {α : Type} (a b : Array α) : a.toList <+: (a ++ b).toList := by
  rw [Array.toList_append]; exact List.prefix_append _ _

private theorem pushUse_prefix (out : Array Finding) (line : Nat) (pa : Path) (s : Sh) (u : Use) :
    out.toList <+: (pushUse out line pa s u).toList := by
  unfold pushUse; cases Finding.use? line pa s u <;> first | exact List.prefix_refl _ | exact prefix_push out _

private theorem addrUse_prefix (w : Bool) (line : Nat) (pa : Path) (a : Sh) (out : Array Finding) :
    out.toList <+: (addrUse w line pa a out).1.toList := by
  unfold addrUse; cases a.bad with
  | none => exact List.prefix_refl _
  | some _ => dsimp only; split; exact prefix_push out _; exact pushUse_prefix out _ _ _ _

private theorem mfast_findings_prefix {σ : Type} (env : Env σ) (ops : Ops σ) (p : Prog)
    (t : Thread) (m : σ) (ts : TSh) (ms : MemShs) (out : Array Finding) (ins : PI) (l : Lvl) :
    out.toList <+: (mfast env ops p t m ts ms out ins l).out.toList := by
  unfold mfast; dsimp only
  cases step ops p (fun _ _ _ _ => ()) t m () with
  | next _ _ _ => exact List.prefix_refl _
  | stop ev _ _ _ => cases ev with | fault _ _ => exact prefix_append_arr out _ | _ => exact List.prefix_refl _

private theorem optElimPush_prefix (o : Option Finding) (a : Array Finding) :
    a.toList <+: (o.elim a a.push).toList := by
  cases o; exact List.prefix_refl _; exact prefix_push a _

private theorem mslow_findings_prefix {σ : Type} (env : Env σ) (ops : Ops σ) (p : Prog)
    (ctl : Bool) (mf : MFn) (t : Thread) (m : σ) (ts : TSh) (ms : MemShs) (out : Array Finding)
    (ins : PI) :
    out.toList <+: (mslow env ops p ctl mf t m ts ms out ins).out.toList := by
  unfold mslow; cases ctl
  · dsimp only
    repeat' (first | exact List.prefix_refl _ | exact prefix_push _ _ | exact prefix_append_arr _ _ | exact pushUse_prefix _ _ _ _ _ | exact optElimPush_prefix _ _ | exact addrUse_prefix _ _ _ _ _ | exact (addrUse_prefix _ _ _ _ _).trans (prefix_push _ _) | exact (addrUse_prefix _ _ _ _ _).trans (optElimPush_prefix _ _) | split | dsimp only)
  · generalize mpre env ops p mf t m ins ts ms = pre
    obtain ⟨t', ms', pc, depth, dst, cs, pa', approx0, enter, mw⟩ := pre; dsimp only
    repeat' (first | exact List.prefix_refl _ | exact prefix_push _ _ | exact prefix_append_arr _ _ | exact pushUse_prefix _ _ _ _ _ | exact optElimPush_prefix _ _ | exact addrUse_prefix _ _ _ _ _ | exact (addrUse_prefix _ _ _ _ _).trans (prefix_push _ _) | exact (addrUse_prefix _ _ _ _ _).trans (optElimPush_prefix _ _) | split | dsimp only)

/-- **Single-step finding monotonicity and soundness.** `mstep` never drops or modifies prior
findings, and every DEFINITE finding in `(mstep ...).out` satisfies `Basis.Holds` and
`MonitorSound.BitsHolds`. -/
theorem mstep_findings_prefix {σ : Type} (env : Env σ) (ops : Ops σ) (p : Prog) (mp : MProg)
    (t : Thread) (m : σ) (ts : TSh) (ms : MemShs) (out : Array Finding) :
    out.toList <+: (mstep env ops p mp t m ts ms out).out.toList ∧
    ∀ f ∈ (mstep env ops p mp t m ts ms out).out,
      f.tier = .definite → f.basis.Holds ∧ BitsHolds f.basis := by
  refine ⟨?_, fun f _ ht => ⟨finding_definite_holds f ht, finding_definite_bits f ht⟩⟩
  unfold mstep; dsimp only; split; exact List.prefix_refl _
  split; exact mfast_findings_prefix ..; split <;> exact mslow_findings_prefix ..

/-- **Multi-step inductive simulation of `mstep` against `Eval.run`.** Running `mrun` for `fuel`
steps produces the exact same evaluator outcome as `Eval.run` with the unit hook (and thus the
same `Out.forget` as `Eval.run` with any hook via `Eval.run_hook_irrelevant`), unless a step
reaches a function missing from `mp` (where `mrun` fails closed with `.stop`). -/
theorem mrun_sim_eval {σ : Type} (env : Env σ) (ops : Ops σ) (p : Prog) (mp : MProg) :
    ∀ (fuel : Nat) (t : Thread) (m : σ) (ts : TSh) (ms : MemShs) (out : Array Finding),
      (mrun env ops p mp fuel t m ts ms out).o = Eval.run ops p (fun _ _ _ _ => ()) fuel t m () ∨
      ∃ k < fuel, ∃ t' m' e,
        Eval.run ops p (fun _ _ _ _ => ()) k t m () = .next t' m' () ∧
        (mp.fns[t'.fn]?).getD none = none ∧
        (mrun env ops p mp fuel t m ts ms out).o = .stop e t' m' ()
  | 0, _, _, _, _, _ => .inl rfl
  | fuel + 1, t, m, ts, ms, out => by
    simp only [mrun, Eval.run]
    rcases mstep_o env ops p mp t m ts ms out with heq | ⟨hnone, e, hstop⟩
    · rw [heq]; cases hst : Eval.step ops p (fun _ _ _ _ => ()) t m () with
      | stop ev t' m' u => exact .inl (by dsimp only; exact heq.trans hst)
      | next t' m' u =>
        cases u
        rcases mrun_sim_eval env ops p mp fuel t' m' (mstep env ops p mp t m ts ms out).ts
            (mstep env ops p mp t m ts ms out).ms (mstep env ops p mp t m ts ms out).out with
            ih | ⟨k, hk, t'', m'', e', hrun, hfn, hst'⟩
        · exact .inl ih
        · exact .inr ⟨k + 1, by omega, t'', m'', e', by simp only [Eval.run, hst]; exact hrun, hfn, hst'⟩
    · rw [hstop]; exact .inr ⟨0, Nat.zero_lt_succ fuel, t, m, e, rfl, hnone, by dsimp only; exact hstop⟩

/-- **Multi-step finding monotonicity and DEFINITE soundness.** Across any `fuel`-step monitored
run `mrun`, prior findings are preserved as a prefix and every DEFINITE finding in the final
finding array rests on `Basis.Holds` and `MonitorSound.BitsHolds`. -/
theorem mrun_findings_sound {σ : Type} (env : Env σ) (ops : Ops σ) (p : Prog) (mp : MProg) :
    ∀ (fuel : Nat) (t : Thread) (m : σ) (ts : TSh) (ms : MemShs) (out : Array Finding),
      out.toList <+: (mrun env ops p mp fuel t m ts ms out).out.toList ∧
      ∀ f ∈ (mrun env ops p mp fuel t m ts ms out).out,
        f.tier = .definite → f.basis.Holds ∧ BitsHolds f.basis
  | 0, _, _, _, _, _ => ⟨List.prefix_refl _, fun f _ ht => ⟨finding_definite_holds f ht, finding_definite_bits f ht⟩⟩
  | fuel + 1, t, m, ts, ms, out => by
    simp only [mrun]
    have h1 := (mstep_findings_prefix env ops p mp t m ts ms out).1
    cases ho : (mstep env ops p mp t m ts ms out).o with
    | stop _ _ _ _ => exact ⟨h1, fun f _ ht => ⟨finding_definite_holds f ht, finding_definite_bits f ht⟩⟩
    | next t' m' u =>
      cases u
      obtain ⟨h2, hs2⟩ := mrun_findings_sound env ops p mp fuel t' m'
        (mstep env ops p mp t m ts ms out).ts (mstep env ops p mp t m ts ms out).ms (mstep env ops p mp t m ts ms out).out
      exact ⟨h1.trans h2, hs2⟩

end AIRLean.Sem.FinderBridgeSound
