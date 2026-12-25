/-!
# zlib / DEFLATE decoding (RFC 1950, 1951)

The blob store compresses records with zlib (codec 1, `docs/recording-format.md`). Lean core
has no inflate, so this is a small one. Huffman codes are decoded through a table of the next
`TB` input bits (codes longer than that, which are rare, bit by bit as zlib's `puff.c` does);
the symbol loop of a block is one tail-recursive function over a 64-bit bit buffer, so it
allocates nothing per symbol. The code checks are zlib's (`inflate_table`): an over-subscribed
set of code lengths is refused, and so is an incomplete one, except a literal/length or distance
code with a single one-bit code. Output beyond `limit` bytes is refused while decoding, so a
forged record cannot inflate past the length its header gives. Tested via the compiled
`airlean-test` native suites (`CmdTest.NativeSuite`, `recread inflate`); nothing is proved about it.
-/

namespace AIRLean.Rec.Inflate

/-- The bit reader: the next byte of `src`, and `bitcnt` bits read from earlier bytes but not
used (the bits of `bitbuf` above them are zero). -/
structure Br where
  src : ByteArray
  pos : Nat := 0
  bitbuf : UInt64 := 0
  bitcnt : UInt64 := 0

/-- The output is kept out of the state (a local `out` in each loop), so that it is updated in
place. -/
abbrev M := StateT Br (Except String)

def endsEarly : String := "the compressed data ends early"

/-- Bytes of `src` into the bit buffer until it holds more than `n` (≤ 56) bits or `src` ends. -/
def fill (src : ByteArray) (pos : Nat) (buf cnt n : UInt64) : Nat × UInt64 × UInt64 :=
  if h : pos < src.size ∧ cnt ≤ n then
    have := h.1
    fill src (pos + 1) (buf ||| (src.get! pos).toUInt64 <<< cnt) (cnt + 8) n
  else (pos, buf, cnt)
termination_by src.size - pos

/-- The next `n` (≤ 32) bits, least significant first. -/
def bits (n : UInt64) : M UInt64 := do
  let s ← get
  let (pos, buf, cnt) := fill s.src s.pos s.bitbuf s.bitcnt n
  if cnt < n then throw endsEarly
  set { s with bitbuf := buf >>> n, bitcnt := cnt - n, pos }
  return buf &&& ((1 <<< n) - 1)

/-- Codes up to `TB` bits long are decoded by one lookup in a table of `TSIZE = 2^TB` entries.
(No `Nat` shift on these paths: `Nat.shiftLeft` is a GMP call.) -/
def TB : Nat := 10
def TSIZE : Nat := 1024
def TMASK : UInt64 := 1023

/-- A canonical Huffman code. `table[i]` for the next `TB` input bits `i` (the first bit least
significant) is `sym <<< 4 ||| len` of the code they start with, or 0 when that code is longer
than `TB` bits or unused; then `count` (codes of each length 0..15) and `symbol` (the symbols in
code order) decode it. -/
structure Huff where
  table : Array UInt32
  count : Array Nat
  symbol : Array Nat

/-- The `n` low bits of `c` in reverse order. -/
def reverse (c n : Nat) : Nat := Id.run do
  let mut r := 0
  for k in [0:n] do
    r := 2 * r + (c >>> k) % 2
  return r

/-- The code of the symbols' code lengths (zero: unused), checked as zlib's `inflate_table`;
`lengthCode`: the code-length code of a dynamic block, which must be complete. -/
def Huff.make (lengths : Array Nat) (lengthCode : Bool := false) : Except String Huff := do
  let mut count : Array Nat := Array.replicate 16 0
  for l in lengths do
    count := count.modify l (· + 1)
  let mut left : Int := 1
  for len in [1:16] do
    left := 2 * left - count[len]!
    if left < 0 then throw "over-subscribed Huffman code"
  let max := (List.range 16).foldl (fun m l => if l > 0 && count[l]! != 0 then l else m) 0
  if left > 0 && max != 0 && (lengthCode || max != 1) then throw "incomplete Huffman code"
  let mut offs : Array Nat := Array.replicate 16 0
  let mut next : Array Nat := Array.replicate 16 0
  for len in [1:15] do
    offs := offs.set! (len + 1) (offs[len]! + count[len]!)
  for len in [1:16] do
    next := next.set! len ((next[len - 1]! + count[len - 1]!) * 2)
  let mut symbol : Array Nat := Array.replicate lengths.size 0
  let mut table : Array UInt32 := Array.replicate TSIZE 0
  for i in [0:lengths.size] do
    let l := lengths[i]!
    if l != 0 then
      symbol := symbol.set! offs[l]! i
      offs := offs.modify l (· + 1)
      let c := next[l]!
      next := next.set! l (c + 1)
      if l ≤ TB then
        let e := (i.toUInt32 <<< 4) ||| l.toUInt32
        let step := 2 ^ l
        let mut j := reverse c l
        while j < TSIZE do
          table := table.set! j e
          j := j + step
  return { table, count, symbol }

/-- `sym <<< 4 ||| len` of the code at the start of `buf`, bit by bit (`puff.c`); 0 if none. -/
def Huff.slow (h : Huff) (buf : UInt64) : UInt32 := Id.run do
  let mut code := 0
  let mut first := 0
  let mut index := 0
  for len in [1:16] do
    code := code ||| ((buf >>> (len - 1).toUInt64) &&& 1).toNat
    let c := h.count[len]!
    if code < first + c then
      return (h.symbol[index + (code - first)]!.toUInt32 <<< 4) ||| len.toUInt32
    index := index + c
    first := (first + c) * 2
    code := code * 2
  return 0

/-- `sym <<< 4 ||| len` of the code at the start of `buf`; 0 if none. -/
@[inline] def Huff.peek (h : Huff) (buf : UInt64) : UInt32 :=
  let e := h.table[(buf &&& TMASK).toNat]!
  if e &&& 15 != 0 then e else h.slow buf

/-- The next symbol of code `h`. -/
def decode (h : Huff) : M Nat := do
  let s ← get
  let (pos, buf, cnt) := fill s.src s.pos s.bitbuf s.bitcnt 15
  let e := h.peek buf
  let n := (e &&& 15).toUInt64
  if n == 0 then throw "bad Huffman code"
  if n > cnt then throw endsEarly
  set { s with bitbuf := buf >>> n, bitcnt := cnt - n, pos }
  return (e >>> 4).toNat

def lbase : Array Nat := #[3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59,
  67, 83, 99, 115, 131, 163, 195, 227, 258]
def lext : ByteArray := ⟨#[0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4,
  5, 5, 5, 5, 0]⟩
def dbase : Array Nat := #[1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513,
  769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577]
def dext : ByteArray := ⟨#[0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10,
  11, 11, 12, 12, 13, 13]⟩

/-- `out` followed by `n` bytes copied from position `i` on, byte by byte (the ranges may
overlap). -/
def copyBytes (out : ByteArray) (i n : Nat) : ByteArray :=
  match n with
  | 0 => out
  | n + 1 => copyBytes (out.push (out.get! i)) (i + 1) n

/-- `out` followed by the `n` bytes that start `dst` bytes before its end (the ranges overlap
when `dst < n`: the copy repeats with period `dst`). Long copies go by slices, each doubling
what is copied: a slice cannot be copied within one array in place, so it is extracted first. -/
def copyMatch (out : ByteArray) (dst n : Nat) : ByteArray :=
  if n < 32 then copyBytes out (out.size - dst) n else Id.run do
    let start := out.size
    let mut out := out
    let mut done := 0
    while done < n do
      -- `P[j] = P[j - k * dst]`: the next bytes repeat those `m` (a multiple of `dst`) back
      let m := if done < dst then dst else done - done % dst
      let k := min m (n - done)
      let from_ := start + done - m
      out := out ++ out.extract from_ (from_ + k)
      done := done + k
    return out

private def codesLoopAux (fuel : Nat) (src : ByteArray) (lit dist : Huff) (limit window : Nat)
    (out : ByteArray) (pos : Nat) (buf cnt : UInt64) :
    Except String (ByteArray × Nat × UInt64 × UInt64) :=
  match fuel with
  | 0 => .error "inflate loop limit exceeded"
  | fuel + 1 =>
    if cnt < 48 && pos < src.size then
      codesLoopAux fuel src lit dist limit window out (pos + 1) (buf ||| (src.get! pos).toUInt64 <<< cnt) (cnt + 8)
    else
      let e := lit.peek buf
      let n := (e &&& 15).toUInt64
      if n == 0 then .error "bad Huffman code" else
      if n > cnt then .error endsEarly else
      let buf := buf >>> n
      let cnt := cnt - n
      let sym := (e >>> 4).toNat
      if sym < 256 then
        if out.size ≥ limit then .error "longer than its length" else
        codesLoopAux fuel src lit dist limit window (out.push sym.toUInt8) pos buf cnt
      else if sym == 256 then .ok (out, pos, buf, cnt)
      else
        let i := sym - 257
        if i ≥ 29 then .error "bad length symbol" else
        let eb := (lext.get! i).toUInt64
        if eb > cnt then .error endsEarly else
        let len := lbase[i]! + (buf &&& ((1 <<< eb) - 1)).toNat
        let buf := buf >>> eb
        let cnt := cnt - eb
        let e := dist.peek buf
        let n := (e &&& 15).toUInt64
        if n == 0 then .error "bad Huffman code" else
        if n > cnt then .error endsEarly else
        let buf := buf >>> n
        let cnt := cnt - n
        let d := (e >>> 4).toNat
        if d ≥ 30 then .error "bad distance symbol" else
        let eb := (dext.get! d).toUInt64
        if eb > cnt then .error endsEarly else
        let dst := dbase[d]! + (buf &&& ((1 <<< eb) - 1)).toNat
        let buf := buf >>> eb
        let cnt := cnt - eb
        if dst > out.size || dst > window then .error "distance too far back" else
        if out.size + len > limit then .error "longer than its length" else
        codesLoopAux fuel src lit dist limit window (copyMatch out dst len) pos buf cnt

/-- The symbols of one compressed block after `out`, up to its end code; refused past `limit`
bytes or for a distance past the `window` the header declares. Returns the output and the bit
reader (`pos`, `buf`, `cnt`) after the block. A call refills the bit buffer to 48 bits, the most
one length/distance pair takes, while `src` lasts. -/
def codesLoop (src : ByteArray) (lit dist : Huff) (limit window : Nat) (out : ByteArray)
    (pos : Nat) (buf cnt : UInt64) : Except String (ByteArray × Nat × UInt64 × UInt64) :=
  codesLoopAux ((src.size - pos) + (limit - out.size) + 2) src lit dist limit window out pos buf cnt

def codes (lit dist : Huff) (out : ByteArray) (limit window : Nat) : M ByteArray := do
  let s ← get
  match codesLoop s.src lit dist limit window out s.pos s.bitbuf s.bitcnt with
  | .ok (out, pos, bitbuf, bitcnt) => set { s with pos, bitbuf, bitcnt }; return out
  | .error e => throw e

/-- The fixed codes (RFC 1951 3.2.6); distance symbols 30 and 31 have codes but are invalid. -/
def fixed : Huff × Huff :=
  let l := Array.replicate 144 8 ++ Array.replicate 112 9 ++ Array.replicate 24 7 ++ Array.replicate 8 8
  match Huff.make l, Huff.make (Array.replicate 32 5) with
  | .ok a, .ok b => (a, b)
  | _, _ => (⟨#[], #[], #[]⟩, ⟨#[], #[], #[]⟩)

def order : Array Nat := #[16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15]

def dynamic : M (Huff × Huff) := do
  let nlen := (← bits 5).toNat + 257
  let ndist := (← bits 5).toNat + 1
  let ncode := (← bits 4).toNat + 4
  if nlen > 286 || ndist > 30 then throw "bad counts"
  let mut cl := Array.replicate 19 0
  for i in [0:ncode] do
    cl := cl.set! order[i]! (← bits 3).toNat
  let lencode ← liftM (Huff.make cl (lengthCode := true))
  let mut lengths : Array Nat := #[]
  while lengths.size < nlen + ndist do
    let sym ← decode lencode
    if sym < 16 then
      lengths := lengths.push sym
    else
      let (v, n) ← match sym with
        | 16 => do
          if lengths.isEmpty then throw "repeat with no first length"
          pure (lengths.back!, 3 + (← bits 2).toNat)
        | 17 => do pure (0, 3 + (← bits 3).toNat)
        | _ => do pure (0, 11 + (← bits 7).toNat)
      if lengths.size + n > nlen + ndist then throw "too many lengths"
      lengths := lengths ++ Array.replicate n v
  if lengths[256]! == 0 then throw "no end-of-block code"
  let lit ← liftM (Huff.make (lengths.extract 0 nlen))
  let dist ← liftM (Huff.make (lengths.extract nlen (nlen + ndist)))
  return (lit, dist)
where liftM {α} (e : Except String α) : M α := StateT.lift e

/-- A stored block: the bit buffer is dropped to the byte boundary (whole bytes in it were read
ahead from `src`, so they are given back). -/
def stored (out : ByteArray) (limit : Nat) : M ByteArray := do
  let s ← get
  let p := s.pos - (s.bitcnt / 8).toNat
  if p + 4 > s.src.size then throw endsEarly
  let len := (s.src.get! p).toNat + 256 * (s.src.get! (p + 1)).toNat
  let nlen := (s.src.get! (p + 2)).toNat + 256 * (s.src.get! (p + 3)).toNat
  if len != 0xffff - nlen then throw "stored block length does not match its complement"
  if p + 4 + len > s.src.size then throw endsEarly
  if out.size + len > limit then throw "longer than its length"
  set { s with pos := p + 4 + len, bitbuf := 0, bitcnt := 0 }
  return s.src.copySlice (p + 4) out out.size len false

def blocks (limit window : Nat) : M ByteArray := do
  let mut out := ByteArray.emptyWithCapacity (min limit 1048576)
  repeat
    let last ← bits 1
    match ← bits 2 with
    | 0 => out ← stored out limit
    | 1 => out ← codes fixed.1 fixed.2 out limit window
    | 2 => let (l, d) ← dynamic; out ← codes l d out limit window
    | _ => throw "bad block type"
    if last == 1 then break
  return out

/-- Adler-32 sums `(a, c)` over bytes `i..e` of `b`, four at a time, without the modulo (at most
5552 bytes, zlib's `NMAX`, keep them below 2^32). -/
def adlerRun (b : ByteArray) (i e : Nat) (a c : UInt32) : UInt32 × UInt32 :=
  if i + 4 ≤ e then
    let a1 := a + (b.get! i).toUInt32
    let a2 := a1 + (b.get! (i + 1)).toUInt32
    let a3 := a2 + (b.get! (i + 2)).toUInt32
    let a4 := a3 + (b.get! (i + 3)).toUInt32
    adlerRun b (i + 4) e a4 (c + a1 + a2 + a3 + a4)
  else if i < e then
    let a := a + (b.get! i).toUInt32
    adlerRun b (i + 1) e a (c + a)
  else (a, c)
termination_by e - i

def adler32 (b : ByteArray) : UInt32 := Id.run do
  let mut a : UInt32 := 1
  let mut c : UInt32 := 0
  let mut i := 0
  while i < b.size do
    let e := min (i + 5552) b.size
    let (a', c') := adlerRun b i e a c
    a := a' % 65521
    c := c' % 65521
    i := e
  return (c <<< 16) ||| a

/-- The content of zlib stream `src`, refused when it would exceed `limit` bytes, when its
header or Adler-32 check is wrong or when it is not valid DEFLATE data. Bytes after the stream
are ignored. A distance past the window the header declares (`2^(CINFO+8)` bytes) is refused:
zlib refuses it unless it falls inside the output buffer of the same call, which depends on
the caller's buffer sizes (the recorder always declares the largest window, 32 KiB). -/
def zlib (src : ByteArray) (limit : Nat) : Except String ByteArray := do
  if src.size < 2 then throw "no zlib header"
  let cmf := (src.get! 0).toNat
  let flg := (src.get! 1).toNat
  if cmf % 16 != 8 || cmf / 16 > 7 || (cmf * 256 + flg) % 31 != 0 || flg &&& 0x20 != 0 then
    throw "bad zlib header"
  let (out, s) ← (blocks limit (256 * 2 ^ (cmf / 16))).run { src, pos := 2 }
  let p := s.pos - (s.bitcnt / 8).toNat
  if p + 4 > src.size then throw "no Adler-32 check"
  let want := ((src.get! p).toUInt32 <<< 24) ||| ((src.get! (p + 1)).toUInt32 <<< 16) |||
    ((src.get! (p + 2)).toUInt32 <<< 8) ||| (src.get! (p + 3)).toUInt32
  if adler32 out != want then throw "wrong Adler-32 check"
  return out

end AIRLean.Rec.Inflate
