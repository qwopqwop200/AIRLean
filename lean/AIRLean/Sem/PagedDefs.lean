/-!
# A paged byte store (runtime definitions)

Decoupled from `AIRLean.Sem.Paged` refinement proofs so `airlean-bin` stays proof-free.
-/

namespace AIRLean.Sem

structure Paged where
  size : Nat
  page : Nat
  pages : Array (Option ByteArray)
  tmpl : Nat → ByteArray
  touched : Nat := 0
  limit : Nat := 0
  over : Bool := false

instance : Inhabited Paged := ⟨{ size := 0, page := 1, pages := #[], tmpl := fun _ => .empty }⟩

namespace Paged

def new (size page limit : Nat) (tmpl : Nat → ByteArray) : Paged :=
  { size, page, limit, tmpl, pages := Array.replicate ((size + page - 1) / page) none }

def fit (b : ByteArray) (n : Nat) : ByteArray :=
  if b.size = n then b else ⟨(Array.range n).map b.get!⟩

def cur (p : Paged) (k : Nat) : ByteArray :=
  fit (match p.pages[k]? with | some (some b) => b | _ => p.tmpl k) (min p.page (p.size - k * p.page))

def get (p : Paged) (i : Nat) : UInt8 :=
  if i < p.size then (p.cur (i / p.page)).get! (i % p.page) else 0

def isIn (p : Paged) (k : Nat) : Bool :=
  match p.pages[k]? with | some (some _) => true | _ => false

def modify (p : Paged) (k : Nat) (f : ByteArray → ByteArray) : Paged :=
  let ⟨size, page, pages, tmpl, touched, limit, over⟩ := p
  let n := min page (size - k * page)
  let (b, touched) := match pages[k]? with | some (some b) => (b, touched) | _ => (tmpl k, touched + 1)
  let pages := pages.set! k none
  ⟨size, page, pages.set! k (some (fit (f (fit b n)) n)), tmpl, touched, limit, over⟩

def touch (p : Paged) (k : Nat) : Paged :=
  if k < p.pages.size && !p.isIn k then p.modify k id else p

def setByte (p : Paged) (i : Nat) (x : UInt8) : Paged :=
  if i < p.size then p.modify (i / p.page) (·.set! (i % p.page) x) else p

theorem lt_next (lo page : Nat) (hp : 0 < page) : lo < lo / page * page + page := by
  have h1 := Nat.div_add_mod lo page; have h2 := Nat.mod_lt lo hp; rw [Nat.mul_comm] at h1; omega

def segs (page lo hi : Nat) : List (Nat × Nat × Nat) :=
  if h : lo < hi ∧ 0 < page then
    have := lt_next lo page h.2
    (lo / page, lo % page, min hi (lo / page * page + page) - lo / page * page) ::
      segs page (min hi (lo / page * page + page)) hi
  else []
termination_by hi - lo

def touchRange (p : Paged) (lo hi : Nat) : Paged :=
  let fresh := ((segs p.page lo (min hi p.size)).map (·.1)).filter fun k => !p.isIn k
  if p.touched + fresh.length > p.limit then { p with over := true } else fresh.foldl touch p

def flat (p : Paged) : ByteArray := ⟨(Array.range p.size).map p.get⟩

def WF (p : Paged) : Prop := 0 < p.page ∧ p.size ≤ p.pages.size * p.page

end Paged
end AIRLean.Sem
