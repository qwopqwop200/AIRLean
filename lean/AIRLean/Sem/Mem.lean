import AIRLean.Sem.MemDefs

/-!
# Memory

Byte-addressed memory per allocation: device buffers (bindings), constant data, threadgroup
memory, thread-private `alloca`s and global variables. An allocation has an id, an address
space, its bytes (`ByteArray`), a per-byte state and a liveness flag. Pointers (`Ptr`) are an
allocation id and a signed byte offset; id 0 is the null pointer and never an allocation.

Typed loads and stores convert `Val` to and from little-endian bytes as
`tests/sem_ref/layout.py` (`Codec.encode`, `Codec.decode`) does; `tests/lean/test_lean_mem.py` compares
the bytes through `lake exe airlean-test memcheck`.

Byte states (not the codes of Python's `Alloc.state`, which also carry taint):
`0` uninitialised, `1` initialised, `2` part of an `undef` value, `3` part of a `poison` value.
Reading uninitialised bytes is not a fault: `Mem.load` returns the bytes and a flag (the
uninitialised-use rule is a monitor). A scalar with a poison (undef) byte loads as poison
(undef).

**Pointers in memory.** A stored pointer is the address the Python interpreter gives it
(`runopts.PTR_SHIFT`, `runopts.PTR_CENTER`): `id · 2^40 + 2^39 + off` for allocation `id`, and the
plain number `off` for id 0 (null, or a raw GPU address the recording could not map). Ids 1 to
255 are never allocations (`state.RAW_UIDS`: their address range is where real GPU addresses
live), so a raw address decodes to id 0. A pointer whose offset leaves its allocation's window
(`|off| ≥ 2^39`) has no such address: storing it is `Fault.unsupported` (Python makes it
`WILD`).

**Faults** are raised on access only: null (id 0 with an address below `2^32`, as Python's null
region), dead allocation, out of bounds (`off < 0` or `off + n > size`). An access through a raw
GPU address or an unknown id is `Fault.unsupported` (Python: SUSPECT `unresolved-pointer`).
Alignment and aliasing views of one `MTLBuffer` are not modelled here.
-/

namespace AIRLean.Sem
open AIRLean.IR

/-! ## Byte lemmas -/

theorem size_set! (d : ByteArray) (i : Nat) (b : UInt8) : (d.set! i b).size = d.size := by
  cases d; simp [ByteArray.set!, ByteArray.size, Array.set!_eq_setIfInBounds]

theorem get!_set! (d : ByteArray) (i j : Nat) (b : UInt8) :
    (d.set! i b).get! j = if i = j ∧ i < d.size then b else d.get! j := by
  cases d with
  | mk a =>
    simp only [ByteArray.set!, ByteArray.get!, ByteArray.size, Array.set!_eq_setIfInBounds,
      Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
    by_cases h : i = j <;> by_cases h' : i < a.size
    · subst h; simp [h']
    · subst h; simp [h']
    · simp [h]
    · simp [h]

theorem size_putLE (d : ByteArray) (o : Nat) (x : UInt64) (n : Nat) :
    (putLE d o x n).size = d.size := by
  induction n generalizing d o x with
  | zero => rfl
  | succ n ih => simp [putLE, ih]

theorem get!_putLE_out (d : ByteArray) (o : Nat) (x : UInt64) (n j : Nat)
    (h : j < o ∨ o + n ≤ j) : (putLE d o x n).get! j = d.get! j := by
  induction n generalizing d o x with
  | zero => rfl
  | succ n ih =>
    simp only [putLE]; rw [ih _ _ _ (by omega), get!_set!]
    simp; omega

theorem get!_fill (d : ByteArray) (o : Nat) (c : UInt8) (n j : Nat) :
    (fill d o c n).get! j = if o ≤ j ∧ j < o + n ∧ j < d.size then c else d.get! j := by
  induction n generalizing d o with
  | zero => simp [fill]; omega
  | succ n ih =>
    simp only [fill]; rw [ih, get!_set!, size_set!]
    by_cases h1 : o = j
    · subst h1; simp; intros; omega
    · by_cases h2 : o + 1 ≤ j ∧ j < o + 1 + n ∧ j < d.size
      · simp [h2]; omega
      · simp [h1, h2]; omega

theorem get!_copyIn (d : ByteArray) (o : Nat) (c : ByteArray) (i n j : Nat) :
    (copyIn d o c i n).get! j =
      if o + i ≤ j ∧ j < o + i + n ∧ j < d.size then c.get! (j - o) else d.get! j := by
  induction n generalizing d i with
  | zero => simp [copyIn]; omega
  | succ n ih =>
    simp only [copyIn]; rw [ih, get!_set!, size_set!]
    by_cases h1 : o + i = j
    · subst h1; simp; intros; omega
    · by_cases h2 : o + (i + 1) ≤ j ∧ j < o + (i + 1) + n ∧ j < d.size
      · simp [h2]; omega
      · simp [h1, h2]; omega

/-- `getLE` reads only its `n` bytes. -/
theorem getLE_congr (d d' : ByteArray) (o o' n : Nat)
    (h : ∀ j, j < n → d.get! (o + j) = d'.get! (o' + j)) : getLE d o n = getLE d' o' n := by
  induction n generalizing o o' with
  | zero => rfl
  | succ n ih =>
    simp only [getLE]
    have h0 := h 0 (by omega); simp at h0
    rw [h0, ih (o + 1) (o' + 1) (fun j hj => by
      have := h (j + 1) (by omega); rwa [show o + (j + 1) = o + 1 + j by omega,
        show o' + (j + 1) = o' + 1 + j by omega] at this)]

theorem anyEq_congr (d d' : ByteArray) (o o' : Nat) (c : UInt8) (n : Nat)
    (h : ∀ j, j < n → d.get! (o + j) = d'.get! (o' + j)) : anyEq d o c n = anyEq d' o' c n := by
  induction n generalizing o o' with
  | zero => rfl
  | succ n ih =>
    simp only [anyEq]
    have h0 := h 0 (by omega); simp at h0
    rw [h0, ih (o + 1) (o' + 1) (fun j hj => by
      have := h (j + 1) (by omega); rwa [show o + (j + 1) = o + 1 + j by omega,
        show o' + (j + 1) = o' + 1 + j by omega] at this)]

theorem anyEq_fill (d : ByteArray) (o : Nat) (c c' : UInt8) (n : Nat) (h : o + n ≤ d.size) :
    anyEq (fill d o c n) o c' n = (n ≠ 0 && c == c') := by
  have : ∀ k, k ≤ n → anyEq (fill d o c n) (o + (n - k)) c' k = (k ≠ 0 && c == c') := by
    intro k hk
    induction k with
    | zero => simp [anyEq]
    | succ k ih =>
      simp only [anyEq]; rw [get!_fill, ite_eq_left (by omega)]
      rw [show o + (n - (k + 1)) + 1 = o + (n - k) by omega, ih (by omega)]
      cases k <;> simp
  simpa using this n (Nat.le_refl n)

theorem toNat_stPtrFrag (tag : UInt8) (k : Nat) (hk : k < 8) :
    (stPtrFrag tag k).toNat = 16 + (tag.toNat % 30) * 8 + k := by
  unfold stPtrFrag stPtrBase
  have h1 : (tag % 30).toNat = tag.toNat % 30 := by simp [UInt8.toNat_mod]
  have h2 : tag.toNat % 30 < 30 := Nat.mod_lt _ (by decide)
  have h3 : ((tag % 30) * 8).toNat = (tag.toNat % 30) * 8 := by
    rw [UInt8.toNat_mul, h1]; change (tag.toNat % 30 * 8) % 256 = _; omega
  have h4 : ((16 : UInt8) + (tag % 30) * 8).toNat = 16 + (tag.toNat % 30) * 8 := by
    rw [UInt8.toNat_add, h3]; change (16 + tag.toNat % 30 * 8) % 256 = _; omega
  have h5 : k.toUInt8.toNat = k := by simp; omega
  rw [UInt8.toNat_add, h4, h5]; omega

theorem stPtrFrag_ne_lt16 (tag : UInt8) (k : Nat) (hk : k < 8) {c : UInt8} (hc : c.toNat < 16) :
    stPtrFrag tag k ≠ c := by
  intro h
  have := congrArg UInt8.toNat h
  rw [toNat_stPtrFrag tag k hk] at this
  omega

theorem isPtrFrag_stPtrFrag (tag : UInt8) (k : Nat) (hk : k < 8) :
    isPtrFrag (stPtrFrag tag k) = true := by
  simp only [isPtrFrag, decide_eq_true_eq, UInt8.le_iff_toNat_le, toNat_stPtrFrag tag k hk,
    stPtrBase]
  change 16 ≤ 16 + tag.toNat % 30 * 8 + k
  omega

theorem size_putPtrFragGo (s : ByteArray) (o : Nat) (tag : UInt8) (n : Nat) :
    (putPtrFragGo s o tag n).size = s.size := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp [putPtrFragGo, ih, size_set!]

theorem get!_putPtrFragGo (s : ByteArray) (o : Nat) (tag : UInt8) (n j : Nat) :
    (putPtrFragGo s o tag n).get! j =
      if o ≤ j ∧ j < o + n ∧ j < s.size then stPtrFrag tag (j - o) else s.get! j := by
  induction n generalizing s with
  | zero => simp [putPtrFragGo]; omega
  | succ n ih =>
    simp only [putPtrFragGo]; rw [ih, get!_set!, size_set!]
    by_cases h1 : o + n = j
    · subst h1; simp only [show ¬(o ≤ o + n ∧ o + n < o + n ∧ o + n < s.size) by omega, ↓reduceIte,
        true_and, Nat.add_sub_cancel_left]
      by_cases hs : o + n < s.size
      · simp [hs]
      · simp [hs]
    · by_cases h2 : o ≤ j ∧ j < o + n ∧ j < s.size
      · simp [h2]; omega
      · simp [h1, h2]; omega

theorem get!_putPtrFrag (s : ByteArray) (o : Nat) (x : UInt64) (j : Nat) :
    (putPtrFrag s o x).get! j =
      if o ≤ j ∧ j < o + 8 ∧ j < s.size then stPtrFrag (ptrFragTag x) (j - o) else s.get! j :=
  get!_putPtrFragGo s o (ptrFragTag x) 8 j

theorem anyEq_putPtrFrag (s : ByteArray) (o : Nat) (x : UInt64) {c : UInt8} (hc : c.toNat < 16)
    (h : o + 8 ≤ s.size) : anyEq (putPtrFrag s o x) o c 8 = false := by
  have : ∀ k, k ≤ 8 → anyEq (putPtrFrag s o x) (o + (8 - k)) c k = false := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [anyEq]
      rw [get!_putPtrFrag, ite_eq_left (by omega)]
      have hne : (stPtrFrag (ptrFragTag x) (o + (8 - (k + 1)) - o) == c) = false :=
        beq_false_of_ne (stPtrFrag_ne_lt16 _ _ (by omega) hc)
      rw [hne, Bool.false_or, show o + (8 - (k + 1)) + 1 = o + (8 - k) by omega, ih (by omega)]
  simpa using this 8 (Nat.le_refl 8)

theorem allPtrFrag_congr (s s' : ByteArray) (o o' : Nat) (tag : UInt8) (n : Nat)
    (h : ∀ j, j < n → s.get! (o + j) = s'.get! (o' + j)) :
    allPtrFrag s o tag n = allPtrFrag s' o' tag n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [allPtrFrag, h n (by omega), ih (fun j hj => h j (by omega))]

theorem allPtrFrag_putPtrFrag (s : ByteArray) (o : Nat) (x : UInt64) (h : o + 8 ≤ s.size) :
    allPtrFrag (putPtrFrag s o x) o (ptrFragTag x) 8 = true := by
  have : ∀ k, k ≤ 8 → allPtrFrag (putPtrFrag s o x) o (ptrFragTag x) k = true := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [allPtrFrag]
      rw [get!_putPtrFrag, ite_eq_left (by omega), Nat.add_sub_cancel_left, beq_self_eq_true,
        Bool.true_and, ih (by omega)]
  exact this 8 (Nat.le_refl 8)

theorem allPtrFrag_put (s c : ByteArray) (o : Nat) (tag : UInt8) (n : Nat) (h : o + n ≤ s.size) :
    allPtrFrag (copyIn s o c 0 n) o tag n = allPtrFrag c 0 tag n :=
  allPtrFrag_congr _ _ _ _ _ _ fun j hj => by rw [get!_copyIn, ite_eq_left (by omega)]; simp

theorem toNat_mask (w : Nat) (hw : w ≤ 64) : (mask w).toNat = 2 ^ w - 1 := by
  unfold mask
  by_cases h : w ≥ 64
  · have : w = 64 := by omega
    subst this; rfl
  · have hlt : 2 ^ w < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
    have hs : ((1 : UInt64) <<< w.toUInt64).toNat = 2 ^ w := by
      rw [UInt64.toNat_shiftLeft]
      simp [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (show w < 64 by omega)]
      exact hlt
    rw [ite_eq_right h, UInt64.toNat_sub_of_le _ _ (by
      rw [UInt64.le_iff_toNat_le, hs]; exact Nat.one_le_two_pow), hs]
    rfl

theorem toNat_and_mask (x : UInt64) (w : Nat) (hw : w ≤ 64) :
    (x &&& mask w).toNat = x.toNat % 2 ^ w := by
  rw [UInt64.toNat_and, toNat_mask w hw, Nat.and_two_pow_sub_one_eq_mod]

/-- Little-endian bytes read back as written: the low `8 n` bits. -/
theorem getLE_putLE (d : ByteArray) (o : Nat) (x : UInt64) (n : Nat) (hn : n ≤ 8)
    (h : o + n ≤ d.size) : (getLE (putLE d o x n) o n).toNat = x.toNat % 2 ^ (8 * n) := by
  induction n generalizing d o x with
  | zero => simp [getLE, Nat.mod_one]
  | succ n ih =>
    simp only [putLE, getLE]
    rw [get!_putLE_out _ _ _ _ _ (by omega), get!_set!, ite_eq_left (by omega)]
    have ih' := ih (d.set! o x.toUInt8) (o + 1) (x / 256) (by omega) (by rw [size_set!]; omega)
    have hd : (x / 256).toNat = x.toNat / 256 := by rw [UInt64.toNat_div]; rfl
    rw [hd] at ih'
    have hp : 2 ^ (8 * n) ≤ 2 ^ 56 := Nat.pow_le_pow_right (by omega) (by omega)
    have hb : x.toNat / 256 % 2 ^ (8 * n) < 2 ^ (8 * n) := Nat.mod_lt _ (Nat.two_pow_pos _)
    have h8 : 2 ^ (8 * (n + 1)) = 256 * 2 ^ (8 * n) := by
      rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm]
    rw [UInt64.toNat_add, UInt64.toNat_mul, ih', UInt8.toNat_toUInt64, UInt64.toNat_toUInt8, h8,
      Nat.mod_mul]
    have h256 : (256 : UInt64).toNat = 256 := rfl
    rw [h256]
    have hx : x.toNat % 2 ^ 8 < 256 := Nat.mod_lt _ (by decide)
    rw [Nat.mod_eq_of_lt (show x.toNat / 256 % 2 ^ (8 * n) * 256 < 2 ^ 64 by
      have : (2:Nat) ^ 64 = 2 ^ 56 * 256 := by decide
      omega)]
    rw [Nat.mod_eq_of_lt (show x.toNat % 2 ^ 8 + x.toNat / 256 % 2 ^ (8 * n) * 256 < 2 ^ 64 by
      have : (2:Nat) ^ 64 = 2 ^ 56 * 256 := by decide
      omega)]
    have : (2:Nat) ^ 8 = 256 := rfl
    rw [this]; omega

/-! ## Pointer round trip -/

theorem ofAddr_toAddr (p : Ptr) (x : UInt64) (h : p.toAddr? = some x) : Ptr.ofAddr x = p := by
  obtain ⟨a, off⟩ := p
  unfold Ptr.toAddr? at h
  unfold Ptr.ofAddr
  simp only at h
  split at h
  · split at h
    · obtain ⟨h1, h2⟩ := ‹_ ∧ _›
      cases h; subst ‹a = 0›
      have hx : (UInt64.ofNat off.toNat).toNat = off.toNat := by
        simp; omega
      have hu : ((UInt64.ofNat off.toNat) >>> 40).toNat = off.toNat / 2 ^ 40 := by
        simp [UInt64.toNat_shiftRight, hx, Nat.shiftRight_eq_div_pow]
      rw [hu, ite_eq_left (by simp [firstId]; omega), hx]
      simp; omega
    · cases h
  · split at h
    · obtain ⟨h1, h2, h3, h4⟩ := ‹_ ∧ _›
      cases h
      have hx : (UInt64.ofNat (a * 2 ^ 40 + (2 ^ 39 + off).toNat)).toNat =
          a * 2 ^ 40 + (2 ^ 39 + off).toNat := by
        simp [UInt64.toNat_ofNat]; omega
      have hu : ((UInt64.ofNat (a * 2 ^ 40 + (2 ^ 39 + off).toNat)) >>> 40).toNat = a := by
        simp [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; omega
      rw [hu, ite_eq_right (by simp [firstId] at h1 ⊢; omega), hx]
      simp; omega
    · cases h

/-! ## Access faults -/

theorem get?_some {m : Mem} {id : Nat} {a : Alloc} (h : m.get? id = some a) :
    firstId ≤ id ∧ m.allocs[id - firstId]? = some a := by
  unfold Mem.get? at h; split at h
  · cases h
  · exact ⟨by omega, h⟩

/-- An access through a live allocation succeeds exactly when its bytes lie within `[0, size)`,
and faults `oob` otherwise. -/
theorem access_live (m : Mem) (p : Ptr) (n : Nat) (w : Bool) (a : Alloc)
    (ha : m.get? p.alloc = some a) (hl : a.live = true) :
    m.access p n w = if 0 ≤ p.off ∧ p.off + n ≤ a.size then .ok (p.alloc - firstId, p.off.toNat)
      else .error (.oob p.alloc p.off n a.size w) := by
  have h0 : p.alloc ≠ 0 := by have := (get?_some ha).1; simp [firstId] at this; omega
  simp [Mem.access, h0, ha, hl, pure, Except.pure]

/-- `oob` iff the access is not within `[0, size)`. -/
theorem access_oob_iff (m : Mem) (p : Ptr) (n : Nat) (w : Bool) (a : Alloc)
    (ha : m.get? p.alloc = some a) (hl : a.live = true) :
    m.access p n w = .error (.oob p.alloc p.off n a.size w) ↔
      ¬(0 ≤ p.off ∧ p.off + n ≤ a.size) := by
  rw [access_live m p n w a ha hl]; split <;> simp_all

theorem access_dead (m : Mem) (p : Ptr) (n : Nat) (w : Bool) (a : Alloc)
    (ha : m.get? p.alloc = some a) (hl : a.live = false) :
    m.access p n w = .error (.dead p.alloc w) := by
  have h0 : p.alloc ≠ 0 := by have := (get?_some ha).1; simp [firstId] at this; omega
  simp [Mem.access, h0, ha, hl]

theorem access_null (m : Mem) (p : Ptr) (n : Nat) (w : Bool) (h : p.alloc = 0)
    (ho : p.off < 2 ^ 32) : m.access p n w = .error (.nullDeref w) := by
  unfold Mem.access; rw [ite_eq_left h, ite_eq_left ho]

theorem access_ok {m : Mem} {p : Ptr} {n : Nat} {w : Bool} {k o : Nat}
    (h : m.access p n w = .ok (k, o)) :
    ∃ a, m.get? p.alloc = some a ∧ a.live = true ∧ 0 ≤ p.off ∧ p.off + n ≤ a.size ∧
      k = p.alloc - firstId ∧ o = p.off.toNat := by
  by_cases h0 : p.alloc = 0
  · unfold Mem.access at h; rw [ite_eq_left h0] at h; split at h <;> cases h
  cases ha : m.get? p.alloc with
  | none => unfold Mem.access at h; rw [ite_eq_right h0, ha] at h; cases h
  | some a =>
    cases hl : a.live
    · rw [access_dead m p n w a ha hl] at h; cases h
    · rw [access_live m p n w a ha hl] at h
      split at h
      · rename_i hb
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨a, rfl, hl, hb.1, hb.2, rfl, rfl⟩
      · cases h

/-! ## Stores -/

set_option maxRecDepth 4096 in
/-- What a successful store did: the allocation `p` points into (live, the access in bounds)
got the encoded chunk at `p.off`; every other allocation is unchanged. -/
theorem store_ok {L : Layout} {m m' : Mem} {t : Ty} {v : Val} {p : Ptr}
    (h : m.store L t v p = .ok m') :
    ∃ (i : Info) (dc sc : ByteArray) (a : Alloc), L.info t = .ok i ∧ L.encode t v i.size = .ok (dc, sc) ∧
      m.get? p.alloc = some a ∧ a.live = true ∧ 0 ≤ p.off ∧ p.off + i.size ≤ a.size ∧
      ∀ id, m'.get? id =
        if id = p.alloc then some (a.put p.off.toNat dc sc i.size) else m.get? id := by
  unfold Mem.store at h
  cases hi : L.info t with
  | error e => simp [hi, bind, Except.bind] at h
  | ok i =>
    cases hac : m.access p i.size true with
    | error e => simp [hi, hac, bind, Except.bind] at h
    | ok ko =>
      obtain ⟨k, o⟩ := ko
      cases he : L.encode t v i.size with
      | error e => simp [hi, hac, he, bind, Except.bind] at h
      | ok cs =>
        obtain ⟨dc, sc⟩ := cs
        obtain ⟨a, ha, hl, h1, h2, hk, ho⟩ := access_ok hac
        obtain ⟨hf, hak⟩ := get?_some ha
        subst hk
        subst ho
        have hsz : p.alloc - firstId < m.allocs.size := by
          rcases Nat.lt_or_ge (p.alloc - firstId) m.allocs.size with hc | hc
          · exact hc
          · rw [Array.getElem?_eq_none hc] at hak; cases hak
        have hget : m.allocs[p.alloc - firstId]! = a := by
          simp [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, hak]
        simp only [hi, hac, he, bind, Except.bind, pure, Except.pure, hget, Except.ok.injEq] at h
        refine ⟨i, dc, sc, a, rfl, he, ha, hl, h1, h2, fun id => ?_⟩
        subst h
        unfold Mem.get?
        by_cases hid : id < firstId
        · have : id ≠ p.alloc := by omega
          simp [hid, this]
        · simp only [hid, ite_false, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds,
            Array.size_setIfInBounds]
          by_cases he' : id = p.alloc
          · subst he'; simp [hsz, Alloc.put]
          · have : p.alloc - firstId ≠ id - firstId := by omega
            simp [he', this]

/-- A store changes no byte (data or state) outside `[p.off, p.off + size)` of `p`'s
allocation, and no allocation's size or liveness. -/
theorem store_frame {L : Layout} {m m' : Mem} {t : Ty} {v : Val} {p : Ptr} {i : Info}
    (h : m.store L t v p = .ok m') (hi : L.info t = .ok i) (id j : Nat)
    (hd : id ≠ p.alloc ∨ (j : Int) < p.off ∨ p.off + i.size ≤ j) :
    (m'.get? id).map (fun a => (a.data.get! j, a.state.get! j)) =
      (m.get? id).map (fun a => (a.data.get! j, a.state.get! j)) := by
  obtain ⟨i', dc, sc, a, hi', _, ha, _, h1, _, hm⟩ := store_ok h
  rw [hi] at hi'; cases hi'
  rw [hm id]
  split
  · subst id
    simp only [ha, Option.map_some, Alloc.put, get!_copyIn]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  · rfl

theorem store_shape {L : Layout} {m m' : Mem} {t : Ty} {v : Val} {p : Ptr}
    (h : m.store L t v p = .ok m') (id : Nat) :
    (m'.get? id).map (fun a => (a.size, a.live)) = (m.get? id).map (fun a => (a.size, a.live)) := by
  obtain ⟨_, _, _, a, _, _, ha, _, _, _, hm⟩ := store_ok h
  rw [hm id]; split
  · subst id; simp [ha, Alloc.put, Alloc.size, size_copyIn]
  · rfl

/-! ## Load after store -/

theorem getElem!_of_getElem? {xs : Array Alloc} {k : Nat} {a : Alloc} (h : xs[k]? = some a) :
    xs[k]! = a := by
  simp [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, h]

/-- A load after a store at the same pointer reads the stored chunk. -/
theorem load_store {L : Layout} {m m' : Mem} {t t' : Ty} {v : Val} {p : Ptr}
    (h : m.store L t v p = .ok m') :
    ∃ (i : Info) (dc sc : ByteArray) (a : Alloc), L.info t = .ok i ∧ L.encode t v i.size = .ok (dc, sc) ∧
      0 ≤ p.off ∧ p.off + i.size ≤ a.size ∧
      (L.info t' = .ok i →
        m'.load L t' p = (do
          let r ← L.decode t' (a.put p.off.toNat dc sc i.size).data
            (a.put p.off.toNat dc sc i.size).state p.off.toNat
          pure (r, anyEq (a.put p.off.toNat dc sc i.size).state p.off.toNat stUninit i.size))) := by
  obtain ⟨i, dc, sc, a, hi, he, ha, hl, h1, h2, hm⟩ := store_ok h
  refine ⟨i, dc, sc, a, hi, he, h1, h2, fun hi' => ?_⟩
  have ha' : m'.get? p.alloc = some (a.put p.off.toNat dc sc i.size) := by simp [hm]
  have hacc := access_live m' p i.size false _ ha' hl
  have hsz : (a.put p.off.toNat dc sc i.size).size = a.size := by
    simp [Alloc.put, Alloc.size, size_copyIn]
  rw [hsz, ite_eq_left ⟨h1, h2⟩] at hacc
  have hk := getElem!_of_getElem? (get?_some ha').2
  simp [Mem.load, hi', hacc, bind, Except.bind, hk]

theorem anyEq_put (s c : ByteArray) (o n : Nat) (x : UInt8) (h : o + n ≤ s.size) :
    anyEq (copyIn s o c 0 n) o x n = anyEq c 0 x n :=
  anyEq_congr _ _ _ _ _ _ fun j hj => by rw [get!_copyIn, ite_eq_left (by omega)]; simp

theorem getLE_put (d c : ByteArray) (o n : Nat) (h : o + n ≤ d.size) :
    getLE (copyIn d o c 0 n) o n = getLE c 0 n :=
  getLE_congr _ _ _ _ _ fun j hj => by rw [get!_copyIn, ite_eq_left (by omega)]; simp

/-- Load after store of a scalar leaf `t` whose encoding is `x` on `n ≤ 8` bytes: the load
decodes bytes whose little-endian value is `x mod 2^(8 n)`, and none is uninitialised. -/
theorem load_store_leaf {L : Layout} {m m' : Mem} {t : Ty} {v : Val} {p : Ptr} {i : Info}
    {n : Nat} {x : UInt64} (hn : n ≤ 8) (h : m.store L t v p = .ok m')
    (hi : L.info t = .ok i) (hin : i.size = n)
    (he : L.encode t v n = .ok (putLE (zeros n) 0 x n, fill ⟨Array.replicate n stUndef⟩ 0 stInit n))
    (hd : ∀ d s o, L.decode t d s o = if anyEq s o stPoison n then pure (.poison t)
      else if anyEq s o stUndef n then pure (.undef t) else readLeaf t d o) :
    ∃ d : ByteArray, (getLE d p.off.toNat n).toNat = x.toNat % 2 ^ (8 * n) ∧
      m'.load L t p = (do let r ← readLeaf t d p.off.toNat; pure (r, false)) := by
  obtain ⟨i', dc, sc, a, hi', he', h1, h2, hl⟩ := load_store (t' := t) h
  rw [hi] at hi'; cases hi'; subst hin
  rw [he] at he'; cases he'
  have hsz : p.off.toNat + i.size ≤ a.data.size := by simp [Alloc.size] at h2; omega
  have hss : p.off.toNat + i.size ≤ a.state.size := by rw [a.wf]; exact hsz
  have hfill : ∀ c, anyEq (fill ⟨Array.replicate i.size stUndef⟩ 0 stInit i.size) 0 c i.size =
      (i.size ≠ 0 && stInit == c) := fun c => anyEq_fill _ _ _ _ _ (by simp [ByteArray.size])
  refine ⟨copyIn a.data p.off.toNat (putLE (zeros i.size) 0 x i.size) 0 i.size, ?_, ?_⟩
  · rw [getLE_put _ _ _ _ hsz, getLE_putLE _ _ _ _ hn (by simp [zeros, ByteArray.size])]
  · rw [hl hi, hd]
    simp only [Alloc.put, anyEq_put _ _ _ _ _ hss, hfill]
    simp [stInit, stPoison, stUndef, stUninit]

theorem decode_leaf (L : Layout) (t : Ty) (d s : ByteArray) (o : Nat)
    (ht : (∃ w, t = .int w) ∨ (∃ k, t = .float k)) :
    L.decode t d s o = if anyEq s o stPoison (leafSize t) then pure (.poison t)
      else if anyEq s o stUndef (leafSize t) then pure (.undef t) else readLeaf t d o := by
  rcases ht with ⟨w, rfl⟩ | ⟨k, rfl⟩ <;>
    simp [Layout.decode, layoutFuel, Layout.readF, Layout.resolve, pure, Except.pure]

theorem decode_ptr (L : Layout) (pt : Ty) (sp : AddrSpace) (d s : ByteArray) (o : Nat) :
    L.decode (.ptr pt sp) d s o =
      if anyEq s o stPoison 8 then pure (.poison (.ptr pt sp))
      else if anyEq s o stUndef 8 then pure (.undef (.ptr pt sp))
      else if ptrFragOk d s o then readLeaf (.ptr pt sp) d o
      else .error (.unsupported "partially overwritten pointer") := by
  simp [Layout.decode, layoutFuel, Layout.readF, Layout.resolve, leafSize, pure, Except.pure]; rfl

/-- Load after store, integers (`i1` to `i64`): the stored value comes back, initialised. -/
theorem load_store_int (L : Layout) (m m' : Mem) (p : Ptr) (w : Nat) (b : UInt64)
    (hw : w ≤ 64) (hb : b.toNat < 2 ^ w) (h : m.store L (.int w) (.int w b) p = .ok m') :
    m'.load L (.int w) p = .ok (.int w b, false) := by
  have hn : (w + 7) / 8 ≤ 8 := by omega
  obtain ⟨d, hg, hl⟩ := load_store_leaf (x := b &&& mask w)
    (i := ⟨(w + 7) / 8, alignFor L.intAlign w, roundUp ((w + 7) / 8) (alignFor L.intAlign w)⟩) hn h
    (by simp [Layout.info, layoutFuel, Layout.infoF, pure, Except.pure]) rfl
    (by simp [Layout.encode, layoutFuel, Layout.writeF, Layout.resolve, leafBits, hw, bind,
      Except.bind, pure, Except.pure])
    (decode_leaf L _ · · · (.inl ⟨w, rfl⟩))
  rw [hl]
  have hw8 : 2 ^ w ≤ 2 ^ (8 * ((w + 7) / 8)) := Nat.pow_le_pow_right (by omega) (by omega)
  have : getLE d p.off.toNat ((w + 7) / 8) &&& mask w = b := by
    apply UInt64.toNat_inj.mp
    rw [toNat_and_mask _ _ hw, hg, toNat_and_mask _ _ hw, Nat.mod_eq_of_lt hb,
      Nat.mod_eq_of_lt (show b.toNat < 2 ^ (8 * ((w + 7) / 8)) by omega), Nat.mod_eq_of_lt hb]
  simp [readLeaf, hw, this, bind, Except.bind, pure, Except.pure]

/-- Load after store, floats (`half`, `bfloat`, `float`, `double`): the bit pattern comes back,
NaN payloads included. -/
theorem load_store_float (L : Layout) (m m' : Mem) (p : Ptr) (k : FKind) (b : UInt64)
    (hb : b.toNat < 2 ^ k.bits) (h : m.store L (.float k) (.flt k b) p = .ok m') :
    m'.load L (.float k) p = .ok (.flt k b, false) := by
  have h8 : 8 * (k.bits / 8) = k.bits := by cases k <;> rfl
  obtain ⟨d, hg, hl⟩ := load_store_leaf (x := b) (n := k.bits / 8) (i := ⟨k.bits / 8, k.bits / 8, k.bits / 8⟩) (by cases k <;> decide) h
    (by simp [Layout.info, layoutFuel, Layout.infoF, pure, Except.pure]) rfl
    (by simp [Layout.encode, layoutFuel, Layout.writeF, Layout.resolve, leafBits, bind,
      Except.bind, pure, Except.pure])
    (decode_leaf L _ · · · (.inr ⟨k, rfl⟩))
  rw [hl]
  have : getLE d p.off.toNat (k.bits / 8) = b := by
    apply UInt64.toNat_inj.mp; rw [hg, h8, Nat.mod_eq_of_lt hb]
  simp [readLeaf, this, bind, Except.bind, pure, Except.pure]

/-- Load after store, pointers: a pointer that could be stored (it has an address) comes back
as the same allocation and offset, in the loaded type's address space, with intact fragment
provenance. -/
theorem load_store_ptr (L : Layout) (m m' : Mem) (p q : Ptr) (pt : Ty) (sp : AddrSpace)
    (h : m.store L (.ptr pt sp) (.ptr sp q) p = .ok m') :
    m'.load L (.ptr pt sp) p = .ok (.ptr sp q, false) := by
  cases hq : q.toAddr? with
  | none =>
    obtain ⟨_, _, _, _, _, he, _⟩ := store_ok h
    simp [Layout.encode, layoutFuel, Layout.writeF, Layout.resolve, leafBits, hq, bind,
      Except.bind] at he
  | some x =>
    have hi : L.info (.ptr pt sp) = .ok ⟨8, 8, 8⟩ := by
      simp [Layout.info, layoutFuel, Layout.infoF, pure, Except.pure]
    have he : L.encode (.ptr pt sp) (.ptr sp q) 8 =
        .ok (putLE (zeros 8) 0 x 8, putPtrFrag ⟨Array.replicate 8 stUndef⟩ 0 x) := by
      simp [Layout.encode, layoutFuel, Layout.writeF, Layout.resolve, leafBits, hq, bind,
        Except.bind, pure, Except.pure]
    obtain ⟨i', dc, sc, a, hi', he', h1, h2, hl⟩ := load_store (t' := .ptr pt sp) h
    rw [hi] at hi'; cases hi'
    rw [he] at he'
    simp only [Except.ok.injEq, Prod.mk.injEq] at he'
    obtain ⟨rfl, rfl⟩ := he'
    have hsz : p.off.toNat + 8 ≤ a.data.size := by simp [Alloc.size] at h2; omega
    have hss : p.off.toNat + 8 ≤ a.state.size := by rw [a.wf]; exact hsz
    have hgle : getLE (copyIn a.data p.off.toNat (putLE (zeros 8) 0 x 8) 0 8) p.off.toNat 8 = x := by
      apply UInt64.toNat_inj.mp
      rw [getLE_put _ _ _ _ hsz, getLE_putLE _ _ _ _ (by decide) (by simp [zeros, ByteArray.size]),
        Nat.mod_eq_of_lt (UInt64.toNat_lt x)]
    have hstSz : (⟨Array.replicate 8 stUndef⟩ : ByteArray).size = 8 := by decide
    have hpo : anyEq (copyIn a.state p.off.toNat (putPtrFrag ⟨Array.replicate 8 stUndef⟩ 0 x) 0 8)
        p.off.toNat stPoison 8 = false := by
      rw [anyEq_put _ _ _ _ _ hss]
      exact anyEq_putPtrFrag _ 0 x (by decide) (by omega)
    have hud : anyEq (copyIn a.state p.off.toNat (putPtrFrag ⟨Array.replicate 8 stUndef⟩ 0 x) 0 8)
        p.off.toNat stUndef 8 = false := by
      rw [anyEq_put _ _ _ _ _ hss]
      exact anyEq_putPtrFrag _ 0 x (by decide) (by omega)
    have hun : anyEq (copyIn a.state p.off.toNat (putPtrFrag ⟨Array.replicate 8 stUndef⟩ 0 x) 0 8)
        p.off.toNat stUninit 8 = false := by
      rw [anyEq_put _ _ _ _ _ hss]
      exact anyEq_putPtrFrag _ 0 x (by decide) (by omega)
    have hfrag : allPtrFrag (copyIn a.state p.off.toNat (putPtrFrag ⟨Array.replicate 8 stUndef⟩ 0 x) 0 8)
        p.off.toNat (ptrFragTag x) 8 = true := by
      rw [allPtrFrag_put _ _ _ _ _ hss]
      exact allPtrFrag_putPtrFrag _ 0 x (by omega)
    rw [hl hi, decode_ptr]
    simp only [Alloc.put, hpo, hud, hun, ptrFragOk, hgle, hfrag, Bool.or_true, Bool.false_eq_true,
      ↓reduceIte, readLeaf, ofAddr_toAddr q x hq, bind, Except.bind, pure, Except.pure]

/-- Partially overwriting byte 0 of a stored pointer with a non-pointer byte (`i8`) invalidates
its fragment provenance so a subsequent pointer load fails cleanly rather than forging a `Ptr`. -/
theorem load_store_ptr_partial_overwrite_err (L : Layout) (m m' m'' : Mem) (p q : Ptr) (pt : Ty)
    (sp : AddrSpace) (b : UInt64)
    (h1 : m.store L (.ptr pt sp) (.ptr sp q) p = .ok m')
    (h2 : m'.store L (.int 8) (.int 8 b) p = .ok m'') :
    m''.load L (.ptr pt sp) p = .error (.unsupported "partially overwritten pointer") := by
  cases hq : q.toAddr? with
  | none =>
    obtain ⟨_, _, _, _, _, he, _⟩ := store_ok h1
    simp [Layout.encode, layoutFuel, Layout.writeF, Layout.resolve, leafBits, hq, bind,
      Except.bind] at he
  | some x =>
    have hiP : L.info (.ptr pt sp) = .ok ⟨8, 8, 8⟩ := by
      simp [Layout.info, layoutFuel, Layout.infoF, pure, Except.pure]
    have hi8 : L.info (.int 8) = .ok ⟨1, alignFor L.intAlign 8, roundUp 1 (alignFor L.intAlign 8)⟩ := by
      simp [Layout.info, layoutFuel, Layout.infoF, pure, Except.pure]
    have heP : L.encode (.ptr pt sp) (.ptr sp q) 8 =
        .ok (putLE (zeros 8) 0 x 8, putPtrFrag ⟨Array.replicate 8 stUndef⟩ 0 x) := by
      simp [Layout.encode, layoutFuel, Layout.writeF, Layout.resolve, leafBits, hq, bind,
        Except.bind, pure, Except.pure]
    have he8 : L.encode (.int 8) (.int 8 b) 1 =
        .ok (putLE (zeros 1) 0 (b &&& mask 8) 1, fill ⟨Array.replicate 1 stUndef⟩ 0 stInit 1) := by
      simp [Layout.encode, layoutFuel, Layout.writeF, Layout.resolve, leafBits, bind,
        Except.bind, pure, Except.pure]
    obtain ⟨i1, dc1, sc1, a1, hi1, he1, _, hl1, ho1, hs1, hm1⟩ := store_ok h1
    rw [hiP] at hi1; cases hi1
    rw [heP] at he1
    simp only [Except.ok.injEq, Prod.mk.injEq] at he1
    obtain ⟨hdc1, hsc1⟩ := he1
    obtain ⟨i2, dc2, sc2, a2, hi2, he2, ha2, hl2, ho2, hs2, hm2⟩ := store_ok h2
    rw [hi8] at hi2; cases hi2
    rw [he8] at he2
    simp only [Except.ok.injEq, Prod.mk.injEq] at he2
    obtain ⟨hdc2, hsc2⟩ := he2
    have ha2eq : a2 = a1.put p.off.toNat dc1 sc1 8 := by
      have := hm1 p.alloc; simp only [ha2, ↓reduceIte, Option.some.injEq] at this; exact this
    let a'' := a2.put p.off.toNat dc2 sc2 1
    have ha'' : m''.get? p.alloc = some a'' := by
      have := hm2 p.alloc; simp only [↓reduceIte] at this; exact this
    have hsz : p.off.toNat + 8 ≤ a1.data.size := by simp [Alloc.size] at hs1; omega
    have hss : p.off.toNat + 8 ≤ a1.state.size := by rw [a1.wf]; exact hsz
    have ha2_ss : p.off.toNat + 8 ≤ a2.state.size := by
      rw [ha2eq]; simp only [Alloc.put, size_copyIn]; exact hss
    have ha''_sz : a''.size = a1.size := by
      simp only [a'', ha2eq, Alloc.put, Alloc.size, size_copyIn]
    have hacc : m''.access p 8 false = .ok (p.alloc - firstId, p.off.toNat) := by
      rw [access_live m'' p 8 false a'' ha'' hl2, ha''_sz, ite_eq_left ⟨ho1, hs1⟩]
    have hk := getElem!_of_getElem? (get?_some ha'').2
    have hst8Sz : (⟨Array.replicate 8 stUndef⟩ : ByteArray).size = 8 := by decide
    have hst1Sz : (⟨Array.replicate 1 stUndef⟩ : ByteArray).size = 1 := by decide
    have hst0 : a''.state.get! p.off.toNat = stInit := by
      simp only [a'', Alloc.put, get!_copyIn]
      rw [ite_eq_left (by omega), Nat.sub_self, ← hsc2, get!_fill, ite_eq_left (by omega)]
    have hstK : ∀ j, 1 ≤ j → j < 8 →
        a''.state.get! (p.off.toNat + j) = stPtrFrag (ptrFragTag x) j := by
      intro j hj1 hj8
      simp only [a'', Alloc.put, get!_copyIn]
      rw [ite_eq_right (by omega), ha2eq]
      simp only [Alloc.put, get!_copyIn]
      rw [ite_eq_left (by omega), Nat.add_sub_cancel_left, ← hsc1,
        get!_putPtrFrag, ite_eq_left (by omega), Nat.sub_zero]
    have hnoLt : ∀ c : UInt8, c.toNat < 16 → c ≠ stInit → anyEq a''.state p.off.toNat c 8 = false := by
      intro c hc hne
      have h0 : (a''.state.get! p.off.toNat == c) = false := by rw [hst0]; exact beq_false_of_ne hne.symm
      have hk_ne : ∀ j, 1 ≤ j → j < 8 → (a''.state.get! (p.off.toNat + j) == c) = false := by
        intro j hj1 hj8; rw [hstK j hj1 hj8]; exact beq_false_of_ne (stPtrFrag_ne_lt16 _ _ hj8 hc)
      have h1 := hk_ne 1 (by omega) (by omega)
      have h2' := hk_ne 2 (by omega) (by omega)
      have h3 := hk_ne 3 (by omega) (by omega)
      have h4 := hk_ne 4 (by omega) (by omega)
      have h5 := hk_ne 5 (by omega) (by omega)
      have h6 := hk_ne 6 (by omega) (by omega)
      have h7 := hk_ne 7 (by omega) (by omega)
      simp only [anyEq, h0, Bool.false_or]
      rw [show p.off.toNat + 1 + 1 = p.off.toNat + 2 by omega,
          show p.off.toNat + 2 + 1 = p.off.toNat + 3 by omega,
          show p.off.toNat + 3 + 1 = p.off.toNat + 4 by omega,
          show p.off.toNat + 4 + 1 = p.off.toNat + 5 by omega,
          show p.off.toNat + 5 + 1 = p.off.toNat + 6 by omega,
          show p.off.toNat + 6 + 1 = p.off.toNat + 7 by omega]
      simp [h1, h2', h3, h4, h5, h6, h7]
    have hpo : anyEq a''.state p.off.toNat stPoison 8 = false := hnoLt stPoison (by decide) (by decide)
    have hud : anyEq a''.state p.off.toNat stUndef 8 = false := hnoLt stUndef (by decide) (by decide)
    have hany : anyPtrFrag a''.state p.off.toNat 8 = true := by
      simp only [anyPtrFrag]
      have h1 := isPtrFrag_stPtrFrag (ptrFragTag x) 1 (by omega)
      rw [hstK 1 (by omega) (by omega), h1]; simp
    have hall : ∀ tag, allPtrFrag a''.state p.off.toNat tag 8 = false := by
      intro tag
      have h0 : (a''.state.get! (p.off.toNat + 0) == stPtrFrag tag 0) = false := by
        rw [Nat.add_zero, hst0]
        exact beq_false_of_ne (stPtrFrag_ne_lt16 tag 0 (by omega) (by decide)).symm
      simp only [allPtrFrag, h0, Bool.false_and, Bool.and_false]
    simp only [Mem.load, hiP, hacc, hk, decode_ptr, hpo, hud, ptrFragOk, hany, hall,
      Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte, bind, Except.bind]

end AIRLean.Sem
