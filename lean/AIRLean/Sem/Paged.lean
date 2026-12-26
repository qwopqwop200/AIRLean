import AIRLean.Sem.PagedDefs

/-!
# A paged byte store

The interpreter models an `MTLBuffer` of `SPARSE_FROM` (256 MiB) bytes or more sparsely
(`machine.Sparse`): its `PAGE`-byte pages are filled on first access. `Paged` is such a store for
the Lean finder: `size` logical bytes in pages of `page` bytes; a page not yet materialized reads
as its template `tmpl k` (the bytes the interpreter's first touch gives it), a write materializes
it. `touched` counts the materialized pages (the interpreter's `sparse_bytes`); a range operation
that would materialize more than `limit` sets `over` and is not done (the launch is then not
decided here: the interpreter refuses it as too large).

**Refinement.** The store is a flat byte array, `flat`: `get` reads it, `setByte` is
`ByteArray.set!` on it (`flat_setByte`), and materializing a page changes no byte (`get_touch`).
`segs` splits a byte range into page pieces, each byte of the range in a piece of its own page
(`segs_covers`) and every piece inside the range and its page (`mem_segs`): range operations that
are idempotent per byte (the shadow scans and bit updates, `Shadow.MemSh`) give the flat result.
-/

namespace AIRLean.Sem
namespace Paged

/-! ## Proofs -/

theorem get!_mk (a : Array UInt8) (i : Nat) : (ByteArray.mk a).get! i = a[i]?.getD 0 := by
  simp [ByteArray.get!, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?]; rfl

theorem get!_set (d : ByteArray) (i j : Nat) (b : UInt8) :
    (d.set! i b).get! j = if i = j ∧ i < d.size then b else d.get! j := by
  cases d with | mk a =>
    simp only [ByteArray.set!, ByteArray.get!, ByteArray.size, Array.set!_eq_setIfInBounds,
      Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
    by_cases h : i = j
    · subst h; by_cases h' : i < a.size <;> simp [h']
    · simp [h]

theorem size_set (d : ByteArray) (i : Nat) (b : UInt8) : (d.set! i b).size = d.size := by
  cases d; simp [ByteArray.set!, ByteArray.size, Array.set!_eq_setIfInBounds]

theorem fit_size (b : ByteArray) (n : Nat) : (fit b n).size = n := by
  unfold fit; split <;> first | assumption | simp [ByteArray.size]

theorem fit_get (b : ByteArray) (n i : Nat) (h : i < n) : (fit b n).get! i = b.get! i := by
  unfold fit; split <;> first | rfl | (rw [get!_mk]; simp [h])

theorem fit_self (b : ByteArray) (n : Nat) (h : b.size = n) : fit b n = b := by simp [fit, h]

theorem cur_size (p : Paged) (k : Nat) : (p.cur k).size = min p.page (p.size - k * p.page) :=
  fit_size _ _

/-- The bytes of page `k` after `modify`. -/
theorem modify_cur (p : Paged) (k k' : Nat) (f : ByteArray → ByteArray) (hk : k < p.pages.size) :
    (p.modify k f).cur k' =
      if k' = k then fit (f (p.cur k)) (min p.page (p.size - k * p.page)) else p.cur k' := by
  obtain ⟨size, page, pages, tmpl, touched, limit, over⟩ := p
  simp only [modify, cur, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, Array.size_setIfInBounds]
  by_cases h : k' = k
  · subst h; simp only [ite_true, hk]; rw [fit_self _ _ (fit_size _ _)]
    cases pages[k']? with | none => rfl | some o => cases o <;> rfl
  · simp [h, Ne.symm h]

theorem modify_size (p : Paged) (k : Nat) (f : ByteArray → ByteArray) :
    (p.modify k f).size = p.size ∧ (p.modify k f).page = p.page ∧
      (p.modify k f).pages.size = p.pages.size := by
  obtain ⟨size, page, pages, tmpl, touched, limit, over⟩ := p
  simp [modify, Array.set!_eq_setIfInBounds]

theorem modify_wf (p : Paged) (k : Nat) (f : ByteArray → ByteArray) (h : p.WF) :
    (p.modify k f).WF := by
  obtain ⟨h1, h2, h3⟩ := modify_size p k f; unfold WF at *; rw [h1, h2, h3]; exact h

theorem page_lt (p : Paged) (h : p.WF) (i : Nat) (hi : i < p.size) : i / p.page < p.pages.size := by
  obtain ⟨hp, hs⟩ := h; rw [Nat.div_lt_iff_lt_mul hp]; omega

theorem mod_lt_len (p : Paged) (h : p.WF) (i : Nat) (hi : i < p.size) :
    i % p.page < min p.page (p.size - i / p.page * p.page) := by
  have := Nat.mod_lt i h.1; have := Nat.div_add_mod i p.page; rw [Nat.mul_comm] at this
  simp only [Nat.lt_min]; omega

/-- Reading a byte after writing one: `ByteArray.set!` on the flat store. -/
theorem get_setByte (p : Paged) (h : p.WF) (i j : Nat) (x : UInt8) :
    (p.setByte i x).get j = if i = j ∧ i < p.size then x else p.get j := by
  unfold setByte; by_cases hi : i < p.size
  · obtain ⟨hs, hpg, -⟩ := modify_size p (i / p.page) (·.set! (i % p.page) x)
    simp only [hi, ite_true, and_true]; unfold get; rw [hs, modify_cur _ _ _ _ (page_lt p h i hi), hpg]
    by_cases hj : j < p.size
    · simp only [hj, ite_true]
      by_cases hk : j / p.page = i / p.page
      · simp only [hk, ite_true]
        rw [fit_get _ _ _ (by rw [← hk]; exact mod_lt_len p h j hj), get!_set, cur_size]
        have hm := mod_lt_len p h i hi
        by_cases e : i = j
        · subst e; simp [hm]
        · have : i % p.page ≠ j % p.page := fun hmod => e (by
            rw [← Nat.div_add_mod i p.page, ← Nat.div_add_mod j p.page, hk, hmod])
          simp [this, e]
      · simp [hk, show i ≠ j from fun e => hk (by rw [e])]
    · simp [hj, show i ≠ j by omega]
  · simp only [hi, ite_false, and_false]

theorem setByte_wf (p : Paged) (h : p.WF) (i : Nat) (x : UInt8) : (p.setByte i x).WF := by
  unfold setByte; split <;> first | exact modify_wf _ _ _ h | exact h

theorem setByte_size (p : Paged) (i : Nat) (x : UInt8) : (p.setByte i x).size = p.size := by
  unfold setByte; split <;> first | exact (modify_size _ _ _).1 | rfl

/-- Materializing a page changes no byte. -/
theorem get_touch (p : Paged) (k j : Nat) : (p.touch k).get j = p.get j := by
  unfold touch; split
  · next hk =>
    obtain ⟨hs, hpg, -⟩ := modify_size p k id
    unfold get; rw [hs, hpg]
    split
    · rw [modify_cur _ _ _ _ (by simp at hk; exact hk.1)]
      split
      · next e => subst e; simp only [id]; rw [fit_self _ _ (cur_size _ _)]
      · rfl
    · rfl
  · rfl

theorem flat_size (p : Paged) : p.flat.size = p.size := by simp [flat, ByteArray.size]

theorem flat_get (p : Paged) (i : Nat) : p.flat.get! i = p.get i := by
  rw [flat, get!_mk]; by_cases hi : i < p.size <;> simp [hi, get]

theorem ext_get (a b : ByteArray) (hs : a.size = b.size) (h : ∀ i, a.get! i = b.get! i) : a = b := by
  obtain ⟨a⟩ := a; obtain ⟨b⟩ := b; congr; apply Array.ext
  · simpa [ByteArray.size] using hs
  · intro i h1 h2; have := h i
    simp only [ByteArray.get!, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] at this
    simpa [h1, h2] using this

/-- The page store refines the flat store: a byte write is `ByteArray.set!` on `flat`. -/
theorem flat_setByte (p : Paged) (h : p.WF) (i : Nat) (x : UInt8) :
    (p.setByte i x).flat = p.flat.set! i x :=
  ext_get _ _ (by rw [size_set, flat_size, flat_size, setByte_size])
    fun j => by rw [flat_get, get_setByte p h, get!_set, flat_size, flat_get]

theorem mem_segs_aux (page hi k a b : Nat) :
    ∀ n lo, hi - lo ≤ n → (k, a, b) ∈ segs page lo hi →
      lo ≤ k * page + a ∧ k * page + b ≤ hi ∧ a < b ∧ b ≤ page
  | 0, lo, hn, m => by rw [segs] at m; split at m <;> first | omega | simp at m
  | n + 1, lo, hn, m => by
    rw [segs] at m; split at m
    · next h =>
      have hn' := lt_next lo page h.2; have hm := Nat.div_add_mod lo page; rw [Nat.mul_comm] at hm
      rcases List.mem_cons.mp m with e | m
      · simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl, rfl⟩ := e; omega
      · have := mem_segs_aux page hi k a b n (min hi (lo / page * page + page)) (by omega) m; omega
    · simp at m

/-- Every piece of `segs` lies in the range and in its page, and is not empty. -/
theorem mem_segs (page lo hi k a b : Nat) (m : (k, a, b) ∈ segs page lo hi) :
    lo ≤ k * page + a ∧ k * page + b ≤ hi ∧ a < b ∧ b ≤ page :=
  mem_segs_aux page hi k a b _ lo (Nat.le_refl _) m

theorem segs_covers_aux (page hi i : Nat) (hp : 0 < page) (h2 : i < hi) :
    ∀ n lo, hi - lo ≤ n → lo ≤ i →
      ∃ a b, (i / page, a, b) ∈ segs page lo hi ∧ a ≤ i % page ∧ i % page < b
  | 0, lo, hn, h1 => by omega
  | n + 1, lo, hn, h1 => by
    rw [segs]; simp only [show lo < hi ∧ 0 < page from ⟨by omega, hp⟩, and_self, dite_true]
    have hn' := lt_next lo page hp; have hm := Nat.div_add_mod lo page
    have hi' := Nat.div_add_mod i page; have hmi := Nat.mod_lt i hp; rw [Nat.mul_comm] at hm hi'
    by_cases hk : i < min hi (lo / page * page + page)
    · have hdiv : i / page = lo / page := Nat.le_antisymm
        (by have := (Nat.div_lt_iff_lt_mul hp).mpr (by rw [Nat.succ_mul]; omega : i < (lo / page + 1) * page); omega)
        (Nat.div_le_div_right h1)
      exact ⟨lo % page, min hi (lo / page * page + page) - lo / page * page,
        by rw [hdiv]; exact List.mem_cons_self, by rw [hdiv] at hi'; omega, by rw [hdiv] at hi'; omega⟩
    · obtain ⟨a, b, m, ha, hb⟩ := segs_covers_aux page hi i hp h2 n (min hi (lo / page * page + page)) (by omega) (by omega)
      exact ⟨a, b, List.mem_cons_of_mem _ m, ha, hb⟩

/-- Every byte of the range is in a piece of its own page. -/
theorem segs_covers (page lo hi i : Nat) (hp : 0 < page) (h1 : lo ≤ i) (h2 : i < hi) :
    ∃ a b, (i / page, a, b) ∈ segs page lo hi ∧ a ≤ i % page ∧ i % page < b :=
  segs_covers_aux page hi i hp h2 _ lo (Nat.le_refl _) h1

end Paged
end AIRLean.Sem
