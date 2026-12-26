/-!
# Python's `random.Random`, seeded by a string

Bit-exact CPython 3.12 SHA-512 version-2 seeding, MT19937, `uniform(-1, 1)`, and `randbelow`.
-/

namespace AIRLean.Sem.PyRandom

def K : Array UInt64 := #[
  0x428a2f98d728ae22, 0x7137449123ef65cd, 0xb5c0fbcfec4d3b2f, 0xe9b5dba58189dbbc,
  0x3956c25bf348b538, 0x59f111f1b605d019, 0x923f82a4af194f9b, 0xab1c5ed5da6d8118,
  0xd807aa98a3030242, 0x12835b0145706fbe, 0x243185be4ee4b28c, 0x550c7dc3d5ffb4e2,
  0x72be5d74f27b896f, 0x80deb1fe3b1696b1, 0x9bdc06a725c71235, 0xc19bf174cf692694,
  0xe49b69c19ef14ad2, 0xefbe4786384f25e3, 0x0fc19dc68b8cd5b5, 0x240ca1cc77ac9c65,
  0x2de92c6f592b0275, 0x4a7484aa6ea6e483, 0x5cb0a9dcbd41fbd4, 0x76f988da831153b5,
  0x983e5152ee66dfab, 0xa831c66d2db43210, 0xb00327c898fb213f, 0xbf597fc7beef0ee4,
  0xc6e00bf33da88fc2, 0xd5a79147930aa725, 0x06ca6351e003826f, 0x142929670a0e6e70,
  0x27b70a8546d22ffc, 0x2e1b21385c26c926, 0x4d2c6dfc5ac42aed, 0x53380d139d95b3df,
  0x650a73548baf63de, 0x766a0abb3c77b2a8, 0x81c2c92e47edaee6, 0x92722c851482353b,
  0xa2bfe8a14cf10364, 0xa81a664bbc423001, 0xc24b8b70d0f89791, 0xc76c51a30654be30,
  0xd192e819d6ef5218, 0xd69906245565a910, 0xf40e35855771202a, 0x106aa07032bbd1b8,
  0x19a4c116b8d2d0c8, 0x1e376c085141ab53, 0x2748774cdf8eeb99, 0x34b0bcb5e19b48a8,
  0x391c0cb3c5c95a63, 0x4ed8aa4ae3418acb, 0x5b9cca4f7763e373, 0x682e6ff3d6b2b8a3,
  0x748f82ee5defb2fc, 0x78a5636f43172f60, 0x84c87814a1f0ab72, 0x8cc702081a6439ec,
  0x90befffa23631e28, 0xa4506cebde82bde9, 0xbef9a3f7b2c67915, 0xc67178f2e372532b,
  0xca273eceea26619c, 0xd186b8c721c0c207, 0xeada7dd6cde0eb1e, 0xf57d4f7fee6ed178,
  0x06f067aa72176fba, 0x0a637dc5a2c898a6, 0x113f9804bef90dae, 0x1b710b35131c471b,
  0x28db77f523047d84, 0x32caab7b40c72493, 0x3c9ebe0a15c9bebc, 0x431d67c49c100d4c,
  0x4cc5d4becb3e42b6, 0x597f299cfc657e2a, 0x5fcb6fab3ad6faec, 0x6c44198c4a475817]

def H0 : Array UInt64 := #[
  0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
  0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179]

@[inline] def rotr (x n : UInt64) : UInt64 := (x >>> n) ||| (x <<< (64 - n))

def word64 (b : ByteArray) (i : Nat) : UInt64 := Id.run do
  let mut x : UInt64 := 0
  for k in [0:8] do x := (x <<< 8) ||| (b.get! (i + k)).toUInt64
  return x

def block (h : Array UInt64) (b : ByteArray) (off : Nat) : Array UInt64 := Id.run do
  let mut w : Array UInt64 := Array.emptyWithCapacity 80
  for t in [0:16] do w := w.push (word64 b (off + 8 * t))
  for t in [16:80] do
    let x := w[t - 15]!; let y := w[t - 2]!
    w := w.push (w[t - 16]! + (rotr x 1 ^^^ rotr x 8 ^^^ (x >>> 7)) + w[t - 7]! + (rotr y 19 ^^^ rotr y 61 ^^^ (y >>> 6)))
  let mut a := h[0]!; let mut b' := h[1]!; let mut c := h[2]!; let mut d := h[3]!
  let mut e := h[4]!; let mut f := h[5]!; let mut g := h[6]!; let mut hh := h[7]!
  for t in [0:80] do
    let t1 := hh + (rotr e 14 ^^^ rotr e 18 ^^^ rotr e 41) + ((e &&& f) ^^^ (~~~e &&& g)) + K[t]! + w[t]!
    let t2 := (rotr a 28 ^^^ rotr a 34 ^^^ rotr a 39) + ((a &&& b') ^^^ (a &&& c) ^^^ (b' &&& c))
    hh := g; g := f; f := e; e := d + t1; d := c; c := b'; b' := a; a := t1 + t2
  return #[h[0]! + a, h[1]! + b', h[2]! + c, h[3]! + d, h[4]! + e, h[5]! + f, h[6]! + g, h[7]! + hh]

def sha512 (msg : ByteArray) : ByteArray := Id.run do
  let bits := 8 * msg.size
  let pad := (if msg.size % 128 < 112 then 112 else 240) - msg.size % 128
  let mut m := msg.push 0x80
  for _ in [1:pad] do m := m.push 0
  for k in [0:16] do m := m.push (bits >>> (8 * (15 - k))).toUInt8
  let mut h := H0
  for i in [0:m.size / 128] do h := block h m (128 * i)
  let mut out := ByteArray.emptyWithCapacity 64
  for x in h do
    for k in [0:8] do out := out.push (x >>> (8 * (7 - k)).toUInt64).toUInt8
  return out

structure MT where
  mt : Array UInt32
  idx : Nat
  deriving Inhabited

def N : Nat := 624

def initGenrand (s : UInt32) : Array UInt32 := Id.run do
  let mut mt : Array UInt32 := (Array.emptyWithCapacity N).push s
  for i in [1:N] do
    let p := mt[i - 1]!
    mt := mt.push ((1812433253 : UInt32) * (p ^^^ (p >>> 30)) + i.toUInt32)
  return mt

def initByArray (key : Array UInt32) : MT := Id.run do
  let mut mt := initGenrand 19650218
  let mut i := 1; let mut j := 0
  for _ in [0:max N key.size] do
    let p := mt[i - 1]!
    mt := mt.set! i ((mt[i]! ^^^ ((p ^^^ (p >>> 30)) * 1664525)) + key[j]! + j.toUInt32)
    i := i + 1; j := j + 1
    if i ≥ N then mt := mt.set! 0 mt[N - 1]!; i := 1
    if j ≥ key.size then j := 0
  for _ in [0:N - 1] do
    let p := mt[i - 1]!
    mt := mt.set! i ((mt[i]! ^^^ ((p ^^^ (p >>> 30)) * 1566083941)) - i.toUInt32)
    i := i + 1
    if i ≥ N then mt := mt.set! 0 mt[N - 1]!; i := 1
  return { mt := mt.set! 0 0x80000000, idx := N }

def twist (mt : Array UInt32) : Array UInt32 := Id.run do
  let mut mt := mt
  let step (mt : Array UInt32) (k k1 k397 : Nat) : Array UInt32 :=
    let y := (mt[k]! &&& 0x80000000) ||| (mt[k1]! &&& 0x7fffffff)
    mt.set! k (mt[k397]! ^^^ (y >>> 1) ^^^ (if y &&& 1 == 0 then 0 else 0x9908b0df))
  for k in [0:N - 397] do mt := step mt k (k + 1) (k + 397)
  for k in [N - 397:N - 1] do mt := step mt k (k + 1) (k + 397 - N)
  return step mt (N - 1) 0 396

@[inline] def temper (y : UInt32) : UInt32 :=
  let y := y ^^^ (y >>> 11)
  let y := y ^^^ ((y <<< 7) &&& 0x9d2c5680)
  let y := y ^^^ ((y <<< 15) &&& 0xefc60000)
  y ^^^ (y >>> 18)

@[inline] def MT.next (g : MT) : UInt32 × MT :=
  let g := if g.idx ≥ N then { mt := twist g.mt, idx := 0 } else g
  (temper g.mt[g.idx]!, { g with idx := g.idx + 1 })

def ofString (s : String) : MT :=
  let b := s.toUTF8; let b := b ++ sha512 b
  let lead := (List.range b.size).find? (b.get! · != 0) |>.getD b.size
  let n := b.size - lead
  let key := (Array.range ((n + 3) / 4)).map fun j => Id.run do
    let mut w : UInt32 := 0
    for k in [0:4] do
      let back := 4 * j + 4 - k
      w := (w <<< 8) ||| (if back ≤ n then (b.get! (b.size - back)).toUInt32 else 0)
    return w
  initByArray (if key.isEmpty then #[0] else key)

private def MT.belowAux (fuel : Nat) (g : MT) (n : Nat) : Nat × MT :=
  match fuel with
  | 0 => (0, g)
  | fuel + 1 =>
    let (x, g) := g.next; let r := (x >>> (32 - (n.log2 + 1)).toUInt32).toNat
    if r < n then (r, g) else g.belowAux fuel n

def MT.below (g : MT) (n : Nat) : Nat × MT := g.belowAux 1024 n

@[inline] def log2 (q : UInt64) : UInt64 :=
  let a : UInt64 := if q >>> 32 != 0 then 32 else 0; let q := q >>> a
  let b : UInt64 := if q >>> 16 != 0 then 16 else 0; let q := q >>> b
  let c : UInt64 := if q >>> 8 != 0 then 8 else 0; let q := q >>> c
  let d : UInt64 := if q >>> 4 != 0 then 4 else 0; let q := q >>> d
  let e : UInt64 := if q >>> 2 != 0 then 2 else 0; let q := q >>> e
  a + b + c + d + e + (if q >>> 1 != 0 then 1 else 0)

example : log2 1 = 0 ∧ log2 2 = 1 ∧ log2 3 = 1 ∧ log2 0x10000000000000 = 52 ∧
    log2 0xFFFFFFFFFFFFFFFF = 63 := by decide

def roundBits (neg : Bool) (q p mlo bias w : UInt64) : UInt64 :=
  let sign : UInt64 := if neg then 1 <<< (w - 1) else 0
  if q == 0 then sign else
  let m := max (log2 q) mlo; let pm1 := p - 1
  let r : UInt64 := if m ≤ pm1 then q <<< (pm1 - m) else
    let s := m - pm1; let d := q >>> s; let rem := q &&& ((1 <<< s) - 1); let half : UInt64 := 1 <<< (s - 1)
    if rem > half || (rem == half && d &&& 1 == 1) then d + 1 else d
  let (r, m) := if r == 1 <<< p then (r >>> 1, m + 1) else (r, m)
  if r < 1 <<< pm1 then sign ||| r else sign ||| ((m + bias - 52) <<< pm1) ||| (r - (1 <<< pm1))

@[inline] def uniformBits (k p mlo bias w : UInt64) : UInt64 :=
  let one : UInt64 := 0x10000000000000
  if k ≥ one then roundBits false (k - one) p mlo bias w else roundBits true (one - k) p mlo bias w

end AIRLean.Sem.PyRandom
