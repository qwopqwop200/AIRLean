import AIRLean.Sem.Sparse
import AIRLean.Sem.Paged

/-!
# Proofs for `AIRLean.Sem.Sparse`

Decoupled from runtime `AIRLean.Sem.Sparse` so `AirleanBin` depends only on `Sem.PagedDefs`
and never pulls `Sem.Paged` refinement proofs into the runtime binary.
-/

namespace AIRLean.Sem.Sparse
open AIRLean.Sem

/-! ## Proofs: the pages refine the flat bytes -/

theorem flat_storeGo (p : Paged) (h : p.WF) (o : Nat) (c : ByteArray) (i n : Nat) :
    (storeGo p o c i n).flat = copyIn p.flat o c i n := by
  induction n generalizing p i with
  | zero => rfl
  | succ n ih =>
    rw [storeGo, copyIn, ih _ (Paged.setByte_wf p h _ _), Paged.flat_setByte p h]

theorem flat_fillGo (p : Paged) (h : p.WF) (o : Nat) (x : UInt8) (n : Nat) :
    (fillGo p o x n).flat = fill p.flat o x n := by
  induction n generalizing p o with
  | zero => rfl
  | succ n ih =>
    rw [fillGo, fill, ih _ (Paged.setByte_wf p h _ _), Paged.flat_setByte p h]

/-- A store is `Concrete.bytes.store`'s update of the flat data and states. -/
theorem flat_store (d s : Paged) (hd : d.WF) (hs : s.WF) (o : Nat) (bs : ByteArray) (st : Bool) :
    let r := store d s o bs st
    (r.1.flat, r.2.flat) = if st then (d.flat, copyIn s.flat o bs 0 bs.size)
      else (copyIn d.flat o bs 0 bs.size, fill s.flat o stInit bs.size) := by
  unfold store
  cases st <;> simp [flat_storeGo _ hd, flat_storeGo _ hs, flat_fillGo _ hs]

theorem extract_eq (p : Paged) (o n : Nat) (h : o + n ≤ p.size) :
    extract p o n = p.flat.extract o (o + n) := by
  apply ByteArray.ext
  simp only [extract, Paged.flat, ByteArray.data_extract]
  apply Array.ext
  · simp; omega
  · intro i h1 h2
    simp at h1
    simp [Array.getElem_extract]

theorem getElem!_eq (b : ByteArray) (i : Nat) : b[i]! = b.get! i := by
  obtain ⟨a⟩ := b
  by_cases h : i < a.size
  · rw [getElem!_pos (ByteArray.mk a) i h, ByteArray.get!, getElem!_pos a i h]; rfl
  · rw [getElem!_neg (ByteArray.mk a) i h, ByteArray.get!, getElem!_neg a i h]

theorem allInit_eq (s : Paged) (o n : Nat) : allInit s o n = Concrete.allInit s.flat o n := by
  induction n generalizing o with
  | zero => rfl
  | succ n ih =>
    rw [allInit, Concrete.allInit, ih, ← Paged.flat_get, getElem!_eq]

/-- A load is `Concrete.bytes.load`'s answer on the flat data and states. -/
theorem load_eq (d s : Paged) (o n : Nat) (hd : o + n ≤ d.size) (hs : o + n ≤ s.size) :
    load d s o n = let x := d.flat.extract o (o + n)
      if Concrete.allInit s.flat o n then x else x ++ s.flat.extract o (o + n) := by
  simp only [load, extract_eq d o n hd, extract_eq s o n hs, allInit_eq]

/-- Materializing pages changes no byte. -/
theorem get_touch (p : Paged) (o n j : Nat) : (touch p o n).get j = p.get j := by
  unfold touch
  generalize (Paged.segs p.page o (min (o + n) p.size)).map (·.1) = ks
  induction ks generalizing p with
  | nil => rfl
  | cons k ks ih => rw [List.foldl_cons, ih, Paged.get_touch]

/-! ## The paged shadow against the flat one -/

private def flatSh (m : Shadow.MemSh) : Shadow.MemSh :=
  match m.pg with
  | some p => { m with pg := none, st := p.flat ++ bytesOf ((m.size + 63) / 64 * 64 - m.size) 0 }
  | none => m

private def agree (a b : Shadow.MemSh) : Bool :=
  (List.range a.size).all (fun i => a.byte i == b.byte i) && a.bads.size == b.bads.size &&
  [(0, 1), (3, 70), (60, 130), (0, a.size), (a.size - 5, a.size + 3), (a.size, a.size + 40),
    (100, 100)].all fun (lo, hi) => a.scan lo hi 0xFF00 == b.scan lo hi 0xFF00

private def testSpec : Spec where
  size := 300
  page := 64
  seed := "1:2:"
  typeName := "float"
  gen := #[(0, 300)]
  windows := #[(10, bytesOf 50 7, 1), (200, bytesOf 30 0, 2)]
  ext := some (5, 280)

#guard
  let p := shadow testSpec 100
  let bad : Shadow.Sh := { bad := some { kind := .undef, line := 3 } }
  let ops : List (Shadow.MemSh → Shadow.MemSh) := [(·.store 40 8 bad), (·.setBits 3 70 Shadow.fApx true),
    (·.taint 50 100), (·.setBits 0 300 Shadow.fInit false), (·.withExtent 20 250), (·.taintAll),
    (·.store 296 4 {})]
  (ops.foldl (fun (ok, a, b) f => (ok && agree (f a) (f b), f a, f b)) (agree p (flatSh p), p, flatSh p)).1

end AIRLean.Sem.Sparse
