/-!
# SHA-256 (FIPS 180-4) on `ByteArray`

The recording reader checks blob store records against their ids, and `airlean-check` checks a
certificate's recording line, AIR and input bytes, all by SHA-256. Incremental (`State.update`)
so that a file of any size is hashed in bounded memory. Words are `UInt32`; the rounds are a
tail-recursive function over the working variables and a 16-word window of the message schedule,
so nothing is allocated or boxed per block, and a block is read without bounds checks (about
390 MB/s on the M4 Pro, as fast as portable C; `hashlib` uses the ARMv8 SHA-256 instructions,
which pure Lean cannot). `b[i]!` on a `ByteArray` compiles to an out-of-line call, so reads are
`b[i]` with a proof or `b.get! i`. Tested against NIST test vectors in the compiled
`airlean-test` native suites (`CmdTest.NativeSuite`, `recread sha256`); nothing is proved about it.
-/

namespace AIRLean.Rec.Sha256

def K : Vector UInt32 64 := #v[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

/-- The chaining value: eight words, unboxed (a structure of `UInt32` fields). -/
structure H8 where
  a : UInt32
  b : UInt32
  c : UInt32
  d : UInt32
  e : UInt32
  f : UInt32
  g : UInt32
  h : UInt32

def H0 : H8 := ⟨0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19⟩

@[inline] def rotr (x n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))

/-- The big-endian word at byte `i` of `b` (no bounds checks: the caller proves them once per
block). -/
@[inline] def word (b : ByteArray) (i : Nat) (h : i + 4 ≤ b.size) : UInt32 :=
  (b[i].toUInt32 <<< 24) ||| (b[i + 1].toUInt32 <<< 16) ||| (b[i + 2].toUInt32 <<< 8) |||
    b[i + 3].toUInt32

/-- Structural loop for `rem` remaining rounds starting at round `t = 64 - rem`. -/
def roundsLoop : Nat → Nat → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 →
    UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 →
    UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → H8
  | 0, _, a, b, c, d, e, f, g, h, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ =>
    ⟨a, b, c, d, e, f, g, h⟩
  | rem + 1, t, a, b, c, d, e, f, g, h, w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15 =>
    if ht : t < 64 then
      let t1 := h + (rotr e 6 ^^^ rotr e 11 ^^^ rotr e 25) + (g ^^^ (e &&& (f ^^^ g))) + K[t] + w0
      let t2 := (rotr a 2 ^^^ rotr a 13 ^^^ rotr a 22) + ((a &&& b) ||| (c &&& (a ||| b)))
      let w16 := w0 + (rotr w1 7 ^^^ rotr w1 18 ^^^ (w1 >>> 3)) + w9 +
        (rotr w14 17 ^^^ rotr w14 19 ^^^ (w14 >>> 10))
      roundsLoop rem (t + 1) (t1 + t2) a b c (d + t1) e f g w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16
    else ⟨a, b, c, d, e, f, g, h⟩

/-- Rounds `t..63` of a compression. `w0..w15` are words `t..t+15` of the message schedule (the
block's words when `t = 0`); each round also makes word `t + 16`, which the last 16 rounds do not
need. A tail call per round and no array, so the 24 words stay in registers. -/
def rounds (t : Nat) (a b c d e f g h w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : UInt32) :
    H8 :=
  roundsLoop (64 - t) t a b c d e f g h w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15

/-- One compression of the 64-byte block at byte `off` of `b`. -/
@[inline] def block (s : H8) (b : ByteArray) (off : Nat) (h : off + 64 ≤ b.size) : H8 :=
  let r := rounds 0 s.a s.b s.c s.d s.e s.f s.g s.h (word b off (by omega))
    (word b (off + 4) (by omega)) (word b (off + 8) (by omega)) (word b (off + 12) (by omega))
    (word b (off + 16) (by omega)) (word b (off + 20) (by omega)) (word b (off + 24) (by omega))
    (word b (off + 28) (by omega)) (word b (off + 32) (by omega)) (word b (off + 36) (by omega))
    (word b (off + 40) (by omega)) (word b (off + 44) (by omega)) (word b (off + 48) (by omega))
    (word b (off + 52) (by omega)) (word b (off + 56) (by omega)) (word b (off + 60) (by omega))
  ⟨s.a + r.a, s.b + r.b, s.c + r.c, s.d + r.d, s.e + r.e, s.f + r.f, s.g + r.g, s.h + r.h⟩

/-- Compressions of `n` whole blocks of `b` from byte `i` on. -/
def blocksLoop : Nat → H8 → ByteArray → Nat → H8
  | 0, s, _, _ => s
  | n + 1, s, b, i =>
    if h : i + 64 ≤ b.size then blocksLoop n (block s b i h) b (i + 64) else s

/-- Compressions of the whole blocks of `b` from byte `i` on. -/
def blocks (s : H8) (b : ByteArray) (i : Nat) : H8 :=
  blocksLoop ((b.size - i) / 64) s b i

/-- A hash in progress: the chaining value, the bytes of an incomplete block, the length so far. -/
structure State where
  h : H8 := H0
  pending : ByteArray := .empty
  len : Nat := 0

def init : State := {}

/-- Hash the bytes of `b` after those seen so far. -/
def State.update (s : State) (b : ByteArray) : State := Id.run do
  let mut h := s.h
  let mut i := 0
  let mut pending := s.pending
  if pending.size > 0 then
    let take := min (64 - pending.size) b.size
    pending := pending ++ b.extract 0 take
    i := take
    if hp : 64 ≤ pending.size then
      h := block h pending 0 (by omega)
      pending := .empty
  h := blocks h b i
  let rest := i + (b.size - i) / 64 * 64
  if rest < b.size then
    pending := pending ++ b.extract rest b.size
  return { h, pending, len := s.len + b.size }

@[inline] def pushWord (out : ByteArray) (x : UInt32) : ByteArray :=
  out.push (x >>> 24).toUInt8 |>.push (x >>> 16).toUInt8 |>.push (x >>> 8).toUInt8 |>.push x.toUInt8

def H8.toBytes (h : H8) : ByteArray :=
  let out := ByteArray.emptyWithCapacity 32
  let out := pushWord out h.a
  let out := pushWord out h.b
  let out := pushWord out h.c
  let out := pushWord out h.d
  let out := pushWord out h.e
  let out := pushWord out h.f
  let out := pushWord out h.g
  pushWord out h.h

def State.finish (s : State) : ByteArray := Id.run do
  let bits := 8 * s.len
  let padLen := (if s.pending.size < 56 then 56 else 120) - s.pending.size
  let mut tail := ByteArray.mk #[0x80] ++ ByteArray.mk (Array.replicate (padLen - 1) 0)
  for k in [0:8] do
    tail := tail.push (bits >>> (8 * (7 - k))).toUInt8
  let s := s.update tail
  return s.h.toBytes

def hash (b : ByteArray) : ByteArray := (init.update b).finish

@[inline] def hexDigit (n : UInt8) : Char :=
  Char.ofNat (if n < 10 then 48 + n.toNat else 87 + n.toNat)

/-- Lowercase hex of bytes (as Python's `bytes.hex()`). -/
def hex (b : ByteArray) : String := Id.run do
  let mut s := ""
  for x in b do
    s := s.push (hexDigit (x >>> 4)) |>.push (hexDigit (x &&& 15))
  return s

end AIRLean.Rec.Sha256
