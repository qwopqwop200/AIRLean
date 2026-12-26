/-!
# A paged byte store (runtime definitions)

Runtime definitions for `AIRLean.Sem.Paged`, decoupled from the refinement proofs in
`AIRLean.Sem.Paged` so `airlean-bin` does not import proof-heavy modules.
-/

namespace AIRLean.Sem

structure Paged where
  size : Nat
  page : Nat
  /-- Materialized pages, one entry per page. -/
  pages : Array (Option ByteArray)
  /-- Page `k`'s bytes before any write. -/
  tmpl : Nat → ByteArray
  touched : Nat := 0
  limit : Nat := 0
  over : Bool := false

instance : Inhabited Paged := ⟨{ size := 0, page := 1, pages := #[], tmpl := fun _ => .empty }⟩

namespace Paged

/-- A store of `size` bytes, no page materialized. -/
def new (size page limit : Nat) (tmpl : Nat → ByteArray) : Paged :=
  { size, page, limit, tmpl, pages := Array.replicate ((size + page - 1) / page) none }

/-- `b` cut or padded with zeros to `n` bytes. -/
def fit (b : ByteArray) (n : Nat) : ByteArray :=
  if b.size = n then b else ⟨(Array.range n).map b.get!⟩

/-- The bytes of page `k` (its template while it is not materialized). -/
def cur (p : Paged) (k : Nat) : ByteArray :=
  fit (match p.pages[k]? with
    | some (some b) => b
    | _ => p.tmpl k) (min p.page (p.size - k * p.page))

/-- Byte `i` (0 outside the store). -/
def get (p : Paged) (i : Nat) : UInt8 :=
  if i < p.size then (p.cur (i / p.page)).get! (i % p.page) else 0

def isIn (p : Paged) (k : Nat) : Bool :=
  match p.pages[k]? with
  | some (some _) => true
  | _ => false

/-- Page `k` becomes `f` of its bytes, materialized (updated in place when nothing else holds
the store). -/
def modify (p : Paged) (k : Nat) (f : ByteArray → ByteArray) : Paged :=
  let ⟨size, page, pages, tmpl, touched, limit, over⟩ := p
  let n := min page (size - k * page)
  let (b, touched) := match pages[k]? with
    | some (some b) => (b, touched)
    | _ => (tmpl k, touched + 1)
  let pages := pages.set! k none
  ⟨size, page, pages.set! k (some (fit (f (fit b n)) n)), tmpl, touched, limit, over⟩

/-- Materialize page `k`. -/
def touch (p : Paged) (k : Nat) : Paged :=
  if k < p.pages.size && !p.isIn k then p.modify k id else p

def setByte (p : Paged) (i : Nat) (x : UInt8) : Paged :=
  if i < p.size then p.modify (i / p.page) (·.set! (i % p.page) x) else p

theorem lt_next (lo page : Nat) (hp : 0 < page) : lo < lo / page * page + page := by
  have h1 := Nat.div_add_mod lo page
  have h2 := Nat.mod_lt lo hp
  rw [Nat.mul_comm] at h1
  omega

/-- The pieces `(page, from, to)` of bytes `[lo, hi)`, offsets within the page. -/
def segs (page lo hi : Nat) : List (Nat × Nat × Nat) :=
  if h : lo < hi ∧ 0 < page then
    have := lt_next lo page h.2
    (lo / page, lo % page, min hi (lo / page * page + page) - lo / page * page) ::
      segs page (min hi (lo / page * page + page)) hi
  else []
termination_by hi - lo

/-- Materialize the pages of bytes `[lo, hi)`: none and `over` when that would make more than
`limit` pages. -/
def touchRange (p : Paged) (lo hi : Nat) : Paged :=
  let ks := (segs p.page lo (min hi p.size)).map (·.1)
  let fresh := ks.filter fun k => !p.isIn k
  if p.touched + fresh.length > p.limit then { p with over := true }
  else fresh.foldl touch p

/-- The flat bytes. -/
def flat (p : Paged) : ByteArray := ⟨(Array.range p.size).map p.get⟩

/-- `size` bytes, `page`-byte pages, one entry per page. -/
def WF (p : Paged) : Prop := 0 < p.page ∧ p.size ≤ p.pages.size * p.page

end Paged
end AIRLean.Sem
