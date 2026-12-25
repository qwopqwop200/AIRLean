/-!
# AIR lexer

Tokens of one line of LLVM 14 text, exactly as `tests/air_ref/parse.py` cuts them (`_TOKEN_RE`,
alternatives tried in order, the first that matches wins), plus the literal conversions the
parser needs: names with `\XX` escapes, integers, and float literals to their exact bit pattern
(decimal rounded to nearest even as Python's `float()`, `0x` binary64 hex, `0xH` half, `0xR`
bfloat; a literal not exactly representable in a narrower type is an error).

Lines are byte ranges of a `ByteArray` holding valid UTF-8; tokens become `String`s.
-/

namespace AIRLean.IR.Lex

@[inline] def isDigit (c : UInt8) : Bool := 48 ≤ c && c ≤ 57
@[inline] def isAlpha (c : UInt8) : Bool := (65 ≤ c && c ≤ 90) || (97 ≤ c && c ≤ 122)
@[inline] def isHex (c : UInt8) : Bool :=
  isDigit c || (65 ≤ c && c ≤ 70) || (97 ≤ c && c ≤ 102)
/-- `[-A-Za-z$._0-9]`, the characters of an unquoted name. -/
@[inline] def isIdent (c : UInt8) : Bool :=
  isAlpha c || isDigit c || c == 45 || c == 36 || c == 46 || c == 95
/-- `[A-Za-z0-9_.]`, the characters of a keyword after its first. -/
@[inline] def isWord (c : UInt8) : Bool := isAlpha c || isDigit c || c == 95 || c == 46
/-- Python's `\s` on ASCII. -/
@[inline] def isSpace (c : UInt8) : Bool := c == 32 || (9 ≤ c && c ≤ 13) || (28 ≤ c && c ≤ 31)

/-- The byte at `i` if `i < e`, else 0. -/
@[inline] def byteAt (b : ByteArray) (i e : Nat) : UInt8 := if i < e then b.get! i else 0

@[specialize] def skipWhileAux (b : ByteArray) (p : UInt8 → Bool) (fuel i e : Nat) : Nat :=
  match fuel with
  | 0 => i
  | fuel + 1 => if i < e && p (b.get! i) then skipWhileAux b p fuel (i + 1) e else i

/-- The first index in `[i, e)` whose byte fails `p` (or `e`). -/
@[specialize] def skipWhile (b : ByteArray) (p : UInt8 → Bool) (i e : Nat) : Nat :=
  skipWhileAux b p (e - i) i e

def findQuoteAux (b : ByteArray) (fuel i e : Nat) : Option Nat :=
  match fuel with
  | 0 => none
  | fuel + 1 => if i < e then (if b.get! i == 34 then some i else findQuoteAux b fuel (i + 1) e) else none

/-- The index of the next `"` in `[i, e)`. -/
@[inline] def findQuote (b : ByteArray) (i e : Nat) : Option Nat :=
  findQuoteAux b (e - i) i e

/-- The end of the token starting at `i` (`i < e`, `b[i]` not a space). -/
def tokEnd (b : ByteArray) (i e : Nat) : Nat := Id.run do
  let c := b.get! i
  let c1 := byteAt b (i + 1) e
  if c == 37 || c == 64 then                                   -- % @
    if c1 == 34 then
      if let some q := findQuote b (i + 2) e then return q + 1
    if isIdent c1 then return skipWhile b isIdent (i + 1) e
  if c == 33 then                                              -- !
    if c1 == 34 then
      if let some q := findQuote b (i + 2) e then return q + 1
    if isDigit c1 then return skipWhile b isDigit (i + 1) e
    if isAlpha c1 || c1 == 36 || c1 == 46 || c1 == 95 || c1 == 45 then
      return skipWhile b isIdent (i + 2) e
    return i + 1
  if c == 35 && isDigit c1 then return skipWhile b isDigit (i + 1) e      -- #N
  if c == 99 && c1 == 34 then                                  -- c"..."
    if let some q := findQuote b (i + 2) e then return q + 1
  if c == 34 then
    if let some q := findQuote b (i + 1) e then return q + 1
  if c == 48 && c1 == 120 then                                 -- 0x[KLMHR]?hex+
    let c2 := byteAt b (i + 2) e
    if c2 == 75 || c2 == 76 || c2 == 77 || c2 == 72 || c2 == 82 then
      let k := skipWhile b isHex (i + 3) e
      if k > i + 3 then return k
    else
      let k := skipWhile b isHex (i + 2) e
      if k > i + 2 then return k
  if (c == 115 || c == 117) && c1 == 48 && byteAt b (i + 2) e == 120 then      -- s0x u0x
    let k := skipWhile b isHex (i + 3) e
    if k > i + 3 then return k
  let j := if c == 45 || c == 43 then i + 1 else i             -- [-+]?\d+(\.\d*)?([eE][-+]?\d+)?
  if isDigit (byteAt b j e) then
    let k := skipWhile b isDigit j e
    let k := if byteAt b k e == 46 then skipWhile b isDigit (k + 1) e else k
    let x := byteAt b k e
    if x == 101 || x == 69 then
      let m := if byteAt b (k + 1) e == 45 || byteAt b (k + 1) e == 43 then k + 2 else k + 1
      if isDigit (byteAt b m e) then return skipWhile b isDigit m e
    return k
  if isAlpha c || c == 95 then return skipWhile b isWord (i + 1) e
  if c == 46 && c1 == 46 && byteAt b (i + 2) e == 46 then return i + 3
  if c == 59 then return e                                     -- ; comment
  -- any other character (UTF-8 sequence)
  return min e (i + if c < 0x80 then 1 else if c < 0xE0 then 2 else if c < 0xF0 then 3 else 4)

@[inline] def str (b : ByteArray) (i j : Nat) : String := String.fromUTF8! (b.extract i j)

def tokenizeAux (b : ByteArray) (e : Nat) : Nat → Nat → Array String → Array String
  | 0, _, acc => acc
  | fuel + 1, i, acc =>
    let i := skipWhile b isSpace i e
    if i ≥ e then acc
    else if b.get! i == 59 then acc
    else
      let j := tokEnd b i e
      tokenizeAux b e fuel j (acc.push (str b i j))

/-- The tokens of bytes `[s, e)`, without a trailing comment. -/
def tokenize (b : ByteArray) (s e : Nat) : Array String :=
  tokenizeAux b e (e - s + 1) s (Array.mkEmpty 16)

/-! ## Token text -/

/-- Byte `k` of `t`, 0 past its end. -/
@[inline] def tb (t : String) (k : Nat) : UInt8 :=
  if h : k < t.utf8ByteSize then t.getUTF8Byte ⟨k⟩ h else 0

/-- Bytes `[i, j)` of `t` (at character boundaries). Uses direct UTF-8 slice extraction
without copying the full string into a temporary `ByteArray`. -/
@[inline] def slice (t : String) (i j : Nat) : String := String.Pos.Raw.extract t ⟨i⟩ ⟨j⟩

/-- All of `t` from byte `k` on is ASCII digits, and there is at least one. -/
def digitsFrom (t : String) (k : Nat) : Bool :=
  t.utf8ByteSize > k && (List.range (t.utf8ByteSize - k)).all fun j => isDigit (tb t (k + j))

def hexVal (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - 48)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 87)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 55)
  else none

/-- Python's `int(t, 16)` on hex digits only (no sign, at least one digit). -/
def hexNat? (t : String) : Option Nat :=
  if t.isEmpty then none
  else t.foldl (fun acc c => acc.bind fun a => (hexVal c).map (a * 16 + ·)) (some 0)

/-- Python's `int(t)` on `[-+]?[0-9]+`. -/
def int? (t : String) : Option Int :=
  match t.toList with
  | '-' :: r => (String.ofList r).toNat?.map (- ·)
  | '+' :: r => (String.ofList r).toNat?.map (·)
  | r => (String.ofList r).toNat?.map (·)

/-- `_unesc`: `\\` is a backslash and `\XX` the character with code `XX`. -/
def unesc (s : String) : String :=
  if !s.contains '\\' then s else String.ofList (go s.toList [])
where
  go : List Char → List Char → List Char
    | '\\' :: '\\' :: r, acc => go r ('\\' :: acc)
    | '\\' :: a :: b :: r, acc =>
      match hexVal a, hexVal b with
      | some x, some y => go r (Char.ofNat (x * 16 + y) :: acc)
      | _, _ => go (a :: b :: r) ('\\' :: acc)
    | c :: r, acc => go r (c :: acc)
    | [], acc => acc.reverse

/-- A `%name` / `@name` / `%"quoted"` token without its sigil. -/
def nameOf (t : String) : String :=
  if tb t 1 == 34 then unesc (slice t 2 (t.utf8ByteSize - 1)) else slice t 1 t.utf8ByteSize

/-! ## Float literals -/

/-- `n / d` rounded to nearest, ties to even. -/
def roundDiv (n d : Nat) : Nat :=
  let q := n / d
  let r := n % d
  if 2 * r > d || (2 * r == d && q % 2 == 1) then q + 1 else q

/-- The binary64 bits nearest to `(-1)^neg * m * 10^e` (ties to even), as Python's `float()`. -/
def decimalToDouble (neg : Bool) (m : Nat) (e : Int) : Nat :=
  let s := if neg then 1 <<< 63 else 0
  let inf := s ||| 0x7FF0000000000000
  let digits : Int := (toString m).length
  if m == 0 then s
  else if digits - 1 + e > 309 then inf
  else if digits + e < -325 then s
  else
    let (num, den) := if e ≥ 0 then (m * 10 ^ e.toNat, 1) else (m, 10 ^ (-e).toNat)
    -- E = ⌊log2 (num / den)⌋ is `est` or `est - 1`
    let est : Int := (Nat.log2 num : Int) - Nat.log2 den
    let geq (k : Int) : Bool :=
      if k ≥ 0 then num ≥ den * 2 ^ k.toNat else num * 2 ^ (-k).toNat ≥ den
    let E := if geq est then est else est - 1
    if E > 1023 then inf
    else if E ≥ -1022 then
      let k := 52 - E
      let q := if k ≥ 0 then roundDiv (num * 2 ^ k.toNat) den else roundDiv num (den * 2 ^ (-k).toNat)
      if q == 2 ^ 53 then
        (if E + 1 > 1023 then inf else s ||| ((E + 1 + 1023).toNat <<< 52))
      else s ||| ((E + 1023).toNat <<< 52) ||| (q - 2 ^ 52)
    else s ||| roundDiv (num * 2 ^ 1074) den

/-- A decimal literal `[-+]?\d+(\.\d*)?([eE][-+]?\d+)?` as binary64 bits. -/
def decimalBits? (t : String) : Option Nat := do
  let cs := t.toList
  let (neg, cs) := match cs with
    | '-' :: r => (true, r) | '+' :: r => (false, r) | r => (false, r)
  let ip := cs.takeWhile Char.isDigit
  if ip.isEmpty then none
  let cs := cs.drop ip.length
  let (fp, cs) := match cs with
    | '.' :: r => (r.takeWhile Char.isDigit, r.drop (r.takeWhile Char.isDigit).length)
    | r => ([], r)
  let ex : Int ← match cs with
    | [] => some 0
    | c :: r => if c == 'e' || c == 'E' then int? (String.ofList r) else none
  let m := (String.ofList (ip ++ fp)).toNat!
  pure (decimalToDouble neg m (ex - fp.length))

/-- The bits of a binary64 value in a format with `eb` exponent and `mb` mantissa bits, when
the value is exactly representable there (`_float_bits` narrowing). -/
def narrow? (d : Nat) (eb mb : Nat) : Option Nat :=
  let sign := d >>> 63
  let exp := (d >>> 52) % 2048
  let mant := d % 2 ^ 52
  let sbit := sign <<< (eb + mb)
  if exp == 2047 then                                     -- inf / nan: payload must truncate exactly
    let shift := 52 - mb
    if mant % 2 ^ shift != 0 then none
    else some (sbit ||| ((2 ^ eb - 1) <<< mb) ||| (mant >>> shift))
  else if exp == 0 && mant == 0 then some sbit
  else
    let (M, E) : Nat × Int := if exp == 0 then (mant, -1074) else (mant + 2 ^ 52, (exp : Int) - 1075)
    let tz := (List.range 64).find? (fun k => (M >>> k) % 2 == 1) |>.getD 0
    let M := M >>> tz
    let E := E + tz
    let p := Nat.log2 M
    let bias : Int := 2 ^ (eb - 1) - 1
    let emin := 1 - bias
    let top := E + p
    if top > bias then none
    else if top ≥ emin then
      if p > mb then none
      else some (sbit ||| ((top + bias).toNat <<< mb) ||| ((M <<< (mb - p)) - 2 ^ mb))
    else
      let lsb := emin - mb
      if E < lsb then none else some (sbit ||| (M <<< (E - lsb).toNat))

end AIRLean.IR.Lex
