import AIRLean.Prove.Run
import Lean.Data.Json

/-!
# Prove-mode specifications

A specification names a kernel, a launch, the buffers bound to it and what the buffers must hold
after the launch (docs/analyses.md):

    kernel add_u32
    grid 256                      # threads (x [y z]), as dispatchThreads
    threadgroup 64                # threads per threadgroup (x [y z])
    buffer 0 a u32[256]           # [[buffer(0)]]: 256 u32, any contents
    buffer 1 b u32[256]
    buffer 2 out u32[256]
    buffer 3 n u32                # one u32, any value
    buffer 4 k u32 = 7            # fixed contents
    threadgroup_memory 0 256      # [[threadgroup(0)]]: 256 bytes
    const N = 256
    require n <= N
    ensure for i in 0..N: out[i] == (i < n ? a[i] + b[i] : old(out[i]))

Element types: `u8 u16 u32 u64 i8 i16 i32 i64 f16 bf16 f32`. In `require`, `b[e]` is the
element's value before the launch; in `ensure`, after it, and `old(x)` reads before it. A buffer
of one element may be written `b` for `b[0]`. `for v in lo..hi:` repeats the condition for each
`v` from `lo` to `hi - 1` (constants). Operators and functions: see `elabE`.
-/

namespace AIRLean.Prove
open AIRLean.Symb AIRLean.IR AIRLean.Sem
open AIRLean.Sem.Group (Loc)

/-! ## Syntax -/

/-- The type of a spec value: an integer (width, signed), a float, or a truth value. -/
inductive STy where
  | int (w : Nat) (signed : Bool)
  | flt (k : FKind)
  | bool
  deriving BEq, Repr, Inhabited

def STy.size : STy → Nat
  | .int w _ => w / 8
  | .flt k => k.bits / 8
  | .bool => 1

def STy.name : STy → String
  | .int w s => s!"{if s then "i" else "u"}{w}"
  | .flt .half => "f16"
  | .flt .bfloat => "bf16"
  | .flt .float => "f32"
  | .flt .double => "f64"
  | .bool => "bool"

def STy.parse : String → Option STy
  | "u8" => some (.int 8 false) | "u16" => some (.int 16 false)
  | "u32" => some (.int 32 false) | "u64" => some (.int 64 false)
  | "i8" => some (.int 8 true) | "i16" => some (.int 16 true)
  | "i32" => some (.int 32 true) | "i64" => some (.int 64 true)
  | "f16" => some (.flt .half) | "bf16" => some (.flt .bfloat) | "f32" => some (.flt .float)
  | _ => none

inductive Ex where
  | num (n : Nat)
  /-- A decimal float literal (its text). -/
  | flit (s : String)
  | var (name : String)
  | index (buf : String) (i : Ex)
  | old (e : Ex)
  | un (op : String) (e : Ex)
  | bin (op : String) (a b : Ex)
  | cond (c a b : Ex)
  | call (f : String) (args : List Ex)
  deriving Inhabited, Repr

structure Buf where
  slot : Nat
  name : String
  ty : STy
  count : Nat
  /-- Fixed contents (`= v, ...`), element values as given. -/
  fixed : Option (List Ex) := none
  deriving Inhabited

/-- A condition, for each value of its loop variables. -/
structure Cond where
  loops : List (String × Ex × Ex)
  body : Ex
  text : String
  deriving Inhabited

/-- A declared buffer-level data property (range bounds, injectivity, row-wise injectivity,
paged KV-cache mixed-radix layout, or identity mapping). -/
inductive BufProp where
  | range (lo hi : Nat)
  | injective
  | injectiveWithinRows (rowElems distinctElems : Nat)
  | pagedDigits (slotsPerPage elemBytes pageStride : Nat)
  | identity
  deriving BEq, Repr, Inhabited, DecidableEq

/-- True when `e` contains an `old(...)` subexpression. -/
def Ex.hasOld : Ex → Bool
  | .old _ => true
  | .index _ i => i.hasOld
  | .un _ e => e.hasOld
  | .bin _ a b => a.hasOld || b.hasOld
  | .cond c a b => c.hasOld || a.hasOld || b.hasOld
  | .call _ args => hasOldList args
  | .num _ | .flit _ | .var _ => false
where
  hasOldList : List Ex → Bool
    | [] => false
    | e :: es => e.hasOld || hasOldList es

/-- True when condition `c` uses `old(...)` in its body or loop bounds. -/
def Cond.hasOld (c : Cond) : Bool :=
  c.body.hasOld || c.loops.any (fun (_, lo, hi) => lo.hasOld || hi.hasOld)

structure Spec where
  kernel : String := ""
  grid : Dim3 := ⟨1, 1, 1⟩
  tg : Dim3 := ⟨1, 1, 1⟩
  bufs : Array Buf := #[]
  tgmem : Array (Nat × Nat) := #[]
  consts : List (String × Ex) := []
  requires : Array Cond := #[]
  ensures : Array Cond := #[]
  properties : Array (String × BufProp) := #[]
  aliases : List (String × String × Nat) := []
  allowNoop : Bool := false
  ensureWritten : List (String × Nat × Nat) := []
  witnesses : List (String × Nat × Int) := []
  deriving Inhabited

/-! ## Parser -/

inductive Tok where
  | num (n : Nat)
  | flit (s : String)
  | id (s : String)
  | sym (s : String)
  deriving BEq, Repr, Inhabited

def syms : List String :=
  ["..", "<<", ">>", "<=", ">=", "==", "!=", "&&", "||", "+", "-", "*", "/", "%", "&", "|", "^",
   "~", "!", "<", ">", "?", ":", "(", ")", "[", "]", ",", "="]

private def scanExpTail : List Char → List Char × List Char
  | e :: sgn :: r =>
    if (e == 'e' || e == 'E') && (sgn == '+' || sgn == '-') then
      let (ed, r') := r.span fun ch => ch.isAlphanum || ch == '_'
      (e :: sgn :: ed, r')
    else
      (e :: sgn :: r).span fun ch => ch.isAlphanum || ch == '_'
  | r => r.span fun ch => ch.isAlphanum || ch == '_'

private def tokenizeNum (ds : List Char) : Except String Tok :=
  let t := String.ofList ds
  let v := if t.endsWith "f" then none else t.toNat?
  match v with
  | some v => .ok (.num v)
  | none =>
    -- `1f`, `2e3`, `2E3`, `1e-3`: float literals without a point
    if t.endsWith "f" || t.contains 'e' || t.contains 'E' then .ok (.flit t)
    else .error s!"bad number {t}"

private def tokenizeDec (cs : List Char) : Except String (Tok × List Char) :=
  let (intDs, r0) := cs.span Char.isDigit
  -- a float literal: digits '.' digit ... (not the range `..`)
  match r0 with
  | '.' :: d :: r1 =>
    if d.isDigit then
      let (fd, r2) := (d :: r1).span Char.isDigit
      let (exp, r3) := scanExpTail r2
      .ok (.flit (String.ofList (intDs ++ '.' :: (fd ++ exp))), r3)
    else
      (·, r0) <$> tokenizeNum intDs
  | _ =>
    let (exp, r1) := scanExpTail r0
    if exp.isEmpty then (·, r0) <$> tokenizeNum intDs
    else (·, r1) <$> tokenizeNum (intDs ++ exp)

private def tokenizeGo : Nat → List Char → Array Tok → Except String (Array Tok)
  | 0, _, _ => .error "spec tokenizer limit exceeded"
  | _, [], acc => .ok acc
  | fuel + 1, c :: cs, acc =>
    if c.isWhitespace then tokenizeGo fuel cs acc
    else if c == '#' then .ok acc
    else if c.isDigit then
      match c :: cs with
      | '0' :: x :: rest =>
        if x == 'x' || x == 'X' then
          let (hx, rest') := rest.span fun d => d.isAlphanum || d == '_'
          let t := String.ofList ('0' :: x :: hx)
          if hx.isEmpty then .error s!"bad number {t}"
          else
            let v := hx.foldl (fun a ch => a.bind fun a =>
              if ch.isDigit then some (16 * a + (ch.toNat - '0'.toNat))
              else if 'a' ≤ ch ∧ ch ≤ 'f' then some (16 * a + (ch.toNat - 'a'.toNat + 10))
              else if 'A' ≤ ch ∧ ch ≤ 'F' then some (16 * a + (ch.toNat - 'A'.toNat + 10))
              else none) (some 0)
            match v with
            | some v => tokenizeGo fuel rest' (acc.push (.num v))
            | none => .error s!"bad number {t}"
        else
          match tokenizeDec (c :: cs) with
          | .ok (tok, rest') => tokenizeGo fuel rest' (acc.push tok)
          | .error e => .error e
      | _ =>
        match tokenizeDec (c :: cs) with
        | .ok (tok, rest') => tokenizeGo fuel rest' (acc.push tok)
        | .error e => .error e
    else if c.isAlpha || c == '_' then
      let (ds, rest) := (c :: cs).span fun d => d.isAlphanum || d == '_'
      tokenizeGo fuel rest (acc.push (.id (String.ofList ds)))
    else
      match syms.find? fun t => (c :: cs).take t.length == t.toList with
      | some t => tokenizeGo fuel ((c :: cs).drop t.length) (acc.push (.sym t))
      | none => .error s!"unexpected character '{c}'"

def tokenize (s : String) : Except String (Array Tok) :=
  let cs := s.toList
  tokenizeGo (cs.length + 1) cs #[]

abbrev P := StateT (List Tok) (Except String)

def peek : P (Option Tok) := do pure (← get).head?
def advance : P Unit := modify List.tail
def expectSym (s : String) : P Unit := do
  match ← peek with
  | some (.sym t) => if t == s then advance else throw s!"expected '{s}'"
  | _ => throw s!"expected '{s}'"
def ident : P String := do
  match ← peek with
  | some (.id s) => advance; pure s
  | _ => throw "expected a name"

/-- Binary operators by precedence level, loosest first (C's). -/
def levels : List (List String) :=
  [["||"], ["&&"], ["|"], ["^"], ["&"], ["==", "!="], ["<", "<=", ">", ">="], ["<<", ">>"],
   ["+", "-"], ["*", "/", "%"]]

mutual
private def pExprAux (fuel : Nat) : P Ex := do
  match fuel with
  | 0 => throw "expression nesting depth exceeded"
  | fuel + 1 =>
    let c ← pBinAux fuel levels
    match ← peek with
    | some (.sym "?") =>
      advance
      let a ← pExprAux fuel
      expectSym ":"
      let b ← pExprAux fuel
      pure (.cond c a b)
    | _ => pure c

private def pBinAux (fuel : Nat) (lvls : List (List String)) : P Ex := do
  match fuel with
  | 0 => throw "expression nesting depth exceeded"
  | fuel + 1 =>
    match lvls with
    | [] => pUnaryAux fuel
    | ops :: rest =>
      let mut l ← pBinAux fuel rest
      repeat
        match ← peek with
        | some (.sym s) =>
          if ops.contains s then
            advance
            let r ← pBinAux fuel rest
            l := .bin s l r
          else break
        | _ => break
      pure l

private def pUnaryAux (fuel : Nat) : P Ex := do
  match fuel with
  | 0 => throw "expression nesting depth exceeded"
  | fuel + 1 =>
    match ← peek with
    | some (.sym "-") => advance; pure (.un "-" (← pUnaryAux fuel))
    | some (.sym "!") => advance; pure (.un "!" (← pUnaryAux fuel))
    | some (.sym "~") => advance; pure (.un "~" (← pUnaryAux fuel))
    | _ => pPrimaryAux fuel

private def pArgsAux (fuel : Nat) : P (List Ex) := do
  match fuel with
  | 0 => throw "expression nesting depth exceeded"
  | fuel + 1 =>
    expectSym "("
    if (← peek) == some (.sym ")") then advance; return []
    let mut xs := [← pExprAux fuel]
    repeat
      match ← peek with
      | some (.sym ",") => advance; xs := xs ++ [← pExprAux fuel]
      | _ => break
    expectSym ")"
    pure xs

private def pPrimaryAux (fuel : Nat) : P Ex := do
  match fuel with
  | 0 => throw "expression nesting depth exceeded"
  | fuel + 1 =>
    match ← peek with
    | some (.num n) => advance; pure (.num n)
    | some (.flit s) => advance; pure (.flit s)
    | some (.sym "(") =>
      advance
      let e ← pExprAux fuel
      expectSym ")"
      pure e
    | some (.id s) =>
      advance
      match ← peek with
      | some (.sym "[") =>
        advance
        let i ← pExprAux fuel
        expectSym "]"
        pure (.index s i)
      | some (.sym "(") =>
        let args ← pArgsAux fuel
        if s == "old" then
          match args with
          | [e] => pure (.old e)
          | _ => throw "old takes one argument"
        else pure (.call s args)
      | _ => pure (.var s)
    | _ => throw "expected an expression"
end

private def pFuel : P Nat := do pure (((← get).length + 1) * 16 + 64)

def pExpr : P Ex := do pExprAux (← pFuel)
def pBin (lvls : List (List String)) : P Ex := do pBinAux (← pFuel) lvls
def pUnary : P Ex := do pUnaryAux (← pFuel)
def pArgs : P (List Ex) := do pArgsAux (← pFuel)
def pPrimary : P Ex := do pPrimaryAux (← pFuel)

def runP {α : Type} (p : P α) (toks : Array Tok) : Except String α := do
  let (a, rest) ← p.run toks.toList
  unless rest.isEmpty do throw s!"unexpected {reprStr rest.head!}"
  pure a

def parseDim (ws : List String) : Except String Dim3 := do
  let ns ← ws.mapM fun w => match w.toNat? with
    | some n => if n > 0 then pure n else throw "dimension 0"
    | none => throw s!"bad dimension {w}"
  match ns with
  | [x] => pure ⟨x, 1, 1⟩
  | [x, y] => pure ⟨x, y, 1⟩
  | [x, y, z] => pure ⟨x, y, z⟩
  | _ => throw "expected 1 to 3 dimensions"

private def pCondAux (fuel : Nat) : P (List (String × Ex × Ex) × Ex) := do
  match fuel with
  | 0 => throw "too many nested for clauses"
  | fuel + 1 =>
    match ← peek with
    | some (.id "for") =>
      advance
      let v ← ident
      unless (← ident) == "in" do throw "expected 'in'"
      let lo ← pExpr
      expectSym ".."
      let hi ← pExpr
      expectSym ":"
      let (ls, b) ← pCondAux fuel
      pure ((v, lo, hi) :: ls, b)
    | _ => pure ([], ← pExpr)

/-- `for v in lo..hi: body` (any number of `for`s), or `body`. -/
def pCond : P (List (String × Ex × Ex) × Ex) := do
  pCondAux ((← get).length + 1)

private def isValidBufName (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => (c.isAlpha || c == '_') && cs.all fun d => d.isAlphanum || d == '_'

def parseProperty (ws : List String) : Except String (String × BufProp) := do
  match ws with
  | buf :: kind :: args =>
    unless isValidBufName buf do
      throw s!"property: invalid buffer name '{buf}'"
    match kind, args with
    | "injective", [] => pure (buf, .injective)
    | "identity", [] => pure (buf, .identity)
    | "range", [loS, hiS] =>
      let some lo := loS.toNat? | throw s!"property {buf} range: bad lower bound '{loS}'"
      let some hi := hiS.toNat? | throw s!"property {buf} range: bad upper bound '{hiS}'"
      unless lo ≤ hi do throw s!"property {buf} range: lower bound {lo} > upper bound {hi}"
      pure (buf, .range lo hi)
    | "injective_within_rows", [rS, dS] =>
      let some rowElems := rS.toNat? | throw s!"property {buf} injective_within_rows: bad row size '{rS}'"
      let some distinctElems := dS.toNat? | throw s!"property {buf} injective_within_rows: bad distinct count '{dS}'"
      unless rowElems > 0 do throw s!"property {buf} injective_within_rows: row size must be > 0"
      unless distinctElems > 0 && distinctElems ≤ rowElems do
        throw s!"property {buf} injective_within_rows: distinct count {distinctElems} must be in 1..{rowElems}"
      pure (buf, .injectiveWithinRows rowElems distinctElems)
    | "paged_digits", [sS, eS, pS] =>
      let some slotsPerPage := sS.toNat? | throw s!"property {buf} paged_digits: bad slots_per_page '{sS}'"
      let some elemBytes := eS.toNat? | throw s!"property {buf} paged_digits: bad elem_bytes '{eS}'"
      let some pageStride := pS.toNat? | throw s!"property {buf} paged_digits: bad page_stride '{pS}'"
      unless slotsPerPage > 0 do throw s!"property {buf} paged_digits: slots_per_page must be > 0"
      unless elemBytes > 0 do throw s!"property {buf} paged_digits: elem_bytes must be > 0"
      unless slotsPerPage * elemBytes ≤ pageStride do
        throw s!"property {buf} paged_digits: slots_per_page * elem_bytes ({slotsPerPage * elemBytes}) > page_stride ({pageStride})"
      pure (buf, .pagedDigits slotsPerPage elemBytes pageStride)
    | _, _ =>
      throw s!"bad property '{kind}': expected injective | identity | range LO HI | injective_within_rows R D | paged_digits S E P"
  | _ =>
    throw "property BUF (injective | identity | range LO HI | injective_within_rows R D | paged_digits S E P)"

def parseLine (s : Spec) (line : String) : Except String Spec := do
  let words := (line.splitOn " ").filter (· ≠ "")
  let rest := (line.drop (words.headD "").length).trimAscii.toString
  match words with
  | ["kernel", k] => pure { s with kernel := k }
  | "grid" :: ws => pure { s with grid := ← parseDim ws }
  | "threadgroup" :: ws => pure { s with tg := ← parseDim ws }
  | ["threadgroup_memory", i, b] =>
    match i.toNat?, b.toNat? with
    | some i, some b => do
      if s.tgmem.any (·.1 == i) then
        throw s!"threadgroup_memory index {i} given twice"
      pure { s with tgmem := s.tgmem.push (i, b) }
    | _, _ => throw "threadgroup_memory INDEX BYTES"
  | "buffer" :: slot :: name :: tyw :: more =>
    let some slot := slot.toNat? | throw "buffer INDEX NAME TYPE[COUNT]"
    let (tn, count) ← match tyw.splitOn "[" with
      | [t] => pure (t, 1)
      | [t, c] => do
        unless c.endsWith "]" do throw "bad buffer type"
        match (c.dropEnd 1).toString.toNat? with
        | some c => if c > 0 then pure (t, c) else throw "empty buffer"
        | none => throw "bad element count"
      | _ => throw "bad buffer type"
    let some ty := STy.parse tn | throw s!"unknown element type {tn}"
    let fixed ← match more with
      | [] => pure none
      | "=" :: _ =>
        let vtext := ((line.splitOn "=").drop 1 |> "=".intercalate)
        let toks ← tokenize vtext
        let vs ← runP (do
          let mut xs := [← pExpr]
          repeat
            match ← peek with
            | some (.sym ",") => advance; xs := xs ++ [← pExpr]
            | _ => break
          pure xs) toks
        unless vs.length == count do throw s!"{vs.length} values for {count} elements"
        pure (some vs)
      | _ => throw "expected '= values'"
    if s.bufs.any (fun b => b.name == name || b.slot == slot) then
      throw s!"buffer {name} or index {slot} given twice"
    pure { s with bufs := s.bufs.push { slot, name, ty, count, fixed } }
  | "const" :: name :: "=" :: _ =>
    let e ← runP pExpr (← tokenize ((line.splitOn "=").drop 1 |> "=".intercalate))
    pure { s with consts := s.consts ++ [(name, e)] }
  | "require" :: _ =>
    let (loops, body) ← runP pCond (← tokenize rest)
    let cond : Cond := { loops, body, text := rest }
    if cond.hasOld then
      throw "old(...) is not allowed in require preconditions"
    pure { s with requires := s.requires.push cond }
  | "ensure" :: _ =>
    let (loops, body) ← runP pCond (← tokenize rest)
    pure { s with ensures := s.ensures.push { loops, body, text := rest } }
  | "property" :: ws =>
    let prop ← parseProperty ws
    pure { s with properties := s.properties.push prop }
  | "alias" :: _ =>
    let toks ← tokenize rest
    match toks.toList with
    | [.id viewBuf, .sym "=", .id baseBuf, .sym "+", .num off] =>
      unless isValidBufName viewBuf && isValidBufName baseBuf do
        throw "alias VIEW = BASE + BYTE_OFFSET: invalid buffer name"
      pure { s with aliases := s.aliases ++ [(viewBuf, baseBuf, off)] }
    | [.id viewBuf, .sym "=", .id baseBuf] =>
      unless isValidBufName viewBuf && isValidBufName baseBuf do
        throw "alias VIEW = BASE + BYTE_OFFSET: invalid buffer name"
      pure { s with aliases := s.aliases ++ [(viewBuf, baseBuf, 0)] }
    | _ => throw "alias VIEW = BASE + BYTE_OFFSET"
  | ["allow_noop"] => pure { s with allowNoop := true }
  | "allow_noop" :: _ => throw "allow_noop takes no arguments"
  | "ensure_written" :: _ =>
    let toks ← tokenize rest
    match toks.toList with
    | [.id buf, .sym "[", .num lo, .sym "..", .num hi, .sym "]"] =>
      unless isValidBufName buf do
        throw s!"ensure_written: invalid buffer name '{buf}'"
      unless lo < hi do
        throw s!"ensure_written {buf}[{lo}..{hi}]: expected lo < hi"
      pure { s with ensureWritten := s.ensureWritten ++ [(buf, lo, hi)] }
    | _ => throw "ensure_written BUF[LO..HI]"
  | "witness" :: _ =>
    let toks ← tokenize rest
    match toks.toList with
    | [.id buf, .sym "[", .num idx, .sym "]", .sym "=", .num val] =>
      unless isValidBufName buf do
        throw s!"witness: invalid buffer name '{buf}'"
      pure { s with witnesses := s.witnesses ++ [(buf, idx, Int.ofNat val)] }
    | [.id buf, .sym "[", .num idx, .sym "]", .sym "=", .sym "-", .num val] =>
      unless isValidBufName buf do
        throw s!"witness: invalid buffer name '{buf}'"
      pure { s with witnesses := s.witnesses ++ [(buf, idx, -(Int.ofNat val))] }
    | [.id buf, .sym "=", .num val] =>
      unless isValidBufName buf do
        throw s!"witness: invalid buffer name '{buf}'"
      pure { s with witnesses := s.witnesses ++ [(buf, 0, Int.ofNat val)] }
    | [.id buf, .sym "=", .sym "-", .num val] =>
      unless isValidBufName buf do
        throw s!"witness: invalid buffer name '{buf}'"
      pure { s with witnesses := s.witnesses ++ [(buf, 0, -(Int.ofNat val))] }
    | _ => throw "witness BUF[IDX] = VAL"
  | w :: _ => throw s!"unknown statement {w}"
  | [] => pure s

def parseSpec (text : String) : Except String Spec := do
  let mut s : Spec := {}
  let mut n := 0
  for raw in text.splitOn "\n" do
    n := n + 1
    let line := ((raw.splitOn "#").headD "").trimAscii.toString
    if line.isEmpty then continue
    let ctx (e : String) : String := s!"line {n}: {e}"
    match parseLine s line with
    | .ok s' => s := s'
    | .error e => throw (ctx e)
  if s.kernel.isEmpty then throw "no kernel line"
  pure s

abbrev Spec.parse := parseSpec

/-! ## Meaning -/

/-- A spec value: the node and its type (an integer of width `w`; a float as a 64-bit node of
its bit pattern; a truth value as a 1-bit node). -/
structure TV where
  ty : STy
  a : Arg
  deriving Inhabited

/-- Where the spec's buffers are and how their bytes are read. -/
structure Env where
  bufs : Array Buf
  /-- Allocation (address space, id) of each buffer. -/
  allocOf : String → Option (Nat × Nat)
  /-- Bytes before (`false`) and after (`true`) the launch. -/
  byte : Bool → Loc → DM Arg
  ftz : Bool
  /-- Loop and `sum` variables, and constants (type and bit pattern). -/
  vars : List (String × STy × Nat) := []
  final : Bool := false

/-- An error in the spec (not in the kernel). -/
def fail {α : Type} (s : String) : DM α := throw s!"spec: {s}"

/-- Parse a decimal float literal (with optional leading `-` and optional trailing `f`) into
`(neg, sig, exp10)` representing `(-1)^neg * sig * 10^exp10`. -/
def parseDecFloat (s : String) : Option (Bool × Nat × Int) := do
  let t := if s.endsWith "f" then (s.dropEnd 1).toString else s
  let cs := t.toList
  let (neg, cs) := match cs with
    | '-' :: rest => (true, rest)
    | _ => (false, cs)
  let (intDs, r1) := cs.span Char.isDigit
  if intDs.isEmpty then none
  let (fracDs, r2) ← match r1 with
    | '.' :: rest =>
      let (fd, r') := rest.span Char.isDigit
      if fd.isEmpty then none else some (fd, r')
    | _ => some ([], r1)
  let cap := intDs.length + fracDs.length + 10000
  let (exp10, r3) ← match r2 with
    | [] => some ((0 : Int), [])
    | e :: rest =>
      if e == 'e' || e == 'E' then
        let (eneg, rest') := match rest with
          | '-' :: r => (true, r)
          | '+' :: r => (false, r)
          | r => (false, r)
        let (ed, r') := rest'.span Char.isDigit
        if ed.isEmpty then none
        else
          let eval := ed.foldl (fun a c => min cap (10 * a + (c.toNat - '0'.toNat))) 0
          some (if eneg then -(eval : Int) else (eval : Int), r')
      else none
  if !r3.isEmpty then none
  let allDs := intDs ++ fracDs
  let sig := allDs.foldl (fun a c => 10 * a + (c.toNat - '0'.toNat)) 0
  some (neg, sig, exp10 - (fracDs.length : Int))

/-- A float literal's bit pattern in format `k`, rounded directly from exact decimal to target
format `k` (round-to-nearest-even, no double-rounding through binary64). -/
def floatLit (k : FKind) (s : String) : Option Nat := do
  let (neg, sig, exp10) ← parseDecFloat s
  if sig == 0 then return (Float.zeroOf k neg).toNat
  let bl := sig.log2 + 1
  if exp10 ≥ 0 then
    let p := exp10.toNat
    if bl - 1 + 3 * p ≥ 1025 then return (Float.infOf k neg).toNat
  else
    let p := (-exp10).toNat
    if 3 * p ≥ bl + 1080 then return (Float.zeroOf k neg).toNat
    if bl ≥ 4 * p + 1026 then return (Float.infOf k neg).toNat
  let (num, den, e0) : Nat × Nat × Int :=
    if exp10 ≥ 0 then (sig * 5 ^ exp10.toNat, 1, exp10)
    else (sig, 5 ^ (-exp10).toNat, exp10)
  let s0 : Int := 59 + (den.log2 : Int) - (num.log2 : Int)
  let (n0, d0) := if s0 ≥ 0 then (num <<< s0.toNat, den) else (num, den <<< (-s0).toNat)
  let q0 := n0 / d0
  let (m, st, e) : Nat × Bool × Int :=
    if q0 ≥ 2 ^ 59 then (q0, n0 % d0 != 0, e0 - s0)
    else
      let n1 := n0 <<< 1
      (n1 / d0, n1 % d0 != 0, e0 - s0 - 1)
  pure (Float.roundE k neg m.toUInt64 e st).toNat

def STy.width : STy → Nat
  | .int w _ => w
  | .flt k => k.bits
  | .bool => 1

/-- The value of an element from its bytes (`8 * ty.size` bits). -/
def ofRaw (ty : STy) (x : Arg) : DM TV := do
  match ty with
  | .int _ _ => pure ⟨ty, x⟩
  | .flt _ => pure ⟨ty, x⟩
  | .bool =>
    let z ← dm (·.eq 8 x (.imm 0))
    pure ⟨ty, ← dm (·.not1 z)⟩

/-- The bytes of the element at a byte offset, as one node. -/
def rawElem (E : Env) (ty : STy) (loc : Loc) : DM Arg := do
  let bs ← (Array.range ty.size).mapM fun i => E.byte E.final { loc with off := loc.off + i }
  concatBytes bs

def lookup (E : Env) (name : String) : DM Buf := do
  match E.bufs.find? (·.name == name) with
  | some b => pure b
  | none => fail s!"unknown buffer {name}"

def constTV (ty : STy) (v : Nat) : TV := ⟨ty, .imm (v % 2 ^ ty.width)⟩

/-- Convert a literal to the type of the other operand. -/
def literalAs (ty : STy) (e : Ex) : Option TV :=
  match e, ty with
  | .num n, .int w s => if n < 2 ^ (if s then w - 1 else w) then some (constTV ty n) else none
  | .num n, .flt k => (floatLit k s!"{n}.0").map (constTV ty)
  | .flit s, .flt k => (floatLit k s).map (constTV ty)
  | .un "-" (.num n), .int w true => if n ≤ 2 ^ (w - 1) then some (constTV ty (2 ^ w - n)) else none
  | .un "-" (.num n), .flt k => (floatLit k s!"-{n}.0").map (constTV ty)
  | .un "-" (.flit s), .flt k => (floatLit k ("-" ++ s)).map (constTV ty)
  | _, _ => none

def isLit : Ex → Bool
  | .num _ | .flit _ | .un "-" (.num _) | .un "-" (.flit _) => true
  | _ => false

def intOp : String → Bool → Option Symb.Op
  | "+", _ => some .add | "-", _ => some .sub | "*", _ => some .mul
  | "/", false => some .udiv | "/", true => some .sdiv
  | "%", false => some .urem | "%", true => some .srem
  | "&", _ => some .and | "|", _ => some .or | "^", _ => some .xor
  | "<<", _ => some .shl | ">>", false => some .lshr | ">>", true => some .ashr
  | _, _ => none

def fltOp : String → Option Float.FBin
  | "+" => some .add | "-" => some .sub | "*" => some .mul | "/" => some .div
  | _ => none

def fltCmp : String → Option FCmp
  | "<" => some .olt | "<=" => some .ole | ">" => some .ogt | ">=" => some .oge
  | _ => none

def castTo (E : Env) (to : STy) (x : TV) : DM TV := do
  match x.ty, to with
  | .int w s, .int v _ =>
    if w == v then pure ⟨to, x.a⟩
    else if w < v then pure ⟨to, ← dm (if s then (·.sext w v x.a) else (·.zext w v x.a))⟩
    else pure ⟨to, ← dm (·.extract w 0 v x.a)⟩
  | .bool, .int v _ => pure ⟨to, ← dm (·.zext 1 v x.a)⟩
  | .int w s, .flt k => pure ⟨to, ← dm (·.opaque (.itof s w k) x.a)⟩
  | .flt k, .int w s => pure ⟨to, ← dm (·.opaque (.ftoi s w k) x.a)⟩
  | .flt k, .flt ko =>
    if k == ko then pure x
    else if k.bits < ko.bits then pure ⟨to, ← dm (·.opaque (.fpext k ko E.ftz) x.a)⟩
    else pure ⟨to, ← dm (·.opaque (.fptrunc k ko E.ftz) x.a)⟩
  | _, _ => fail s!"no conversion from {x.ty.name} to {to.name}"

/-- Bit-exact `QF_BV` lowering of IEEE-754-2019 NaN-propagating `Sem.Float.minmaxNaN`:
flushes fp32 subnormals when `ftz`, returns canonical `Float.qnan k` if either operand is NaN,
orders `-0.0 < +0.0`, and delegates non-NaN non-both-zero comparisons to `FloatBV.fminmax`. -/
def fminmaxNaNDag (d : Dag) (mx : Bool) (k : FKind) (ftz : Bool) (a b : Arg) : Dag × Arg :=
  let w := k.bits
  let (d, af) := FloatBV.fz32 d k ftz a
  let (d, bf) := FloatBV.fz32 d k ftz b
  let (d, na) := FloatBV.isNaN d k af
  let (d, nb) := FloatBV.isNaN d k bf
  let (d, eitherNaN) := d.or1 na nb
  let (d, magA) := d.bin .and w af (.imm (Float.absMask k).toNat)
  let (d, magB) := d.bin .and w bf (.imm (Float.absMask k).toNat)
  let (d, za) := d.cmp .eq w magA (.imm 0)
  let (d, zb) := d.cmp .eq w magB (.imm 0)
  let (d, bothZero) := d.and1 za zb
  let (d, zeroRes) := if mx then d.bin .and w af bf else d.bin .or w af bf
  let (d, cmpRes) := FloatBV.fminmax d mx k false af bf
  let (d, nonNaN) := d.ite w bothZero zeroRes cmpRes
  d.ite w eitherNaN (.imm (Float.qnan k).toNat) nonNaN

mutual
private def elabEAux (fuel : Nat) (E : Env) (e : Ex) : DM TV := do
  match fuel with
  | 0 => fail "expression evaluation depth exceeded"
  | fuel + 1 =>
    match e with
    | .num n =>
      if n ≥ 2 ^ 64 then fail s!"{n} does not fit 64 bits"
      pure (constTV (if n < 2 ^ 32 then .int 32 false else .int 64 false) n)
    | .flit s => match floatLit .float s with
      | some b => pure (constTV (.flt .float) b)
      | none => fail s!"bad float literal {s}"
    | .var x =>
      match E.vars.lookup x with
      | some (ty, v) => pure (constTV ty v)
      | none => elabEAux fuel E (.index x (.num 0))
    | .index b i =>
      let buf ← lookup E b
      let some (as, al) := E.allocOf b | fail s!"buffer {b} is not bound"
      let iv ← elabEAux fuel E i
      let .int w _ := iv.ty | fail "an index must be an integer"
      let sz := buf.ty.size
      match iv.a with
      | .imm j =>
        if j ≥ buf.count then return constTV buf.ty 0
        ofRaw buf.ty (← rawElem E buf.ty { space := as, alloc := al, off := j * sz })
      | x =>
        -- every element, 0 past the end (the shape of a load at a computed index, `explore`)
        let mut acc : Arg := .imm 0
        for jj in [0:buf.count] do
          let j := buf.count - 1 - jj
          if j ≥ 2 ^ w then continue
          let v ← rawElem E buf.ty { space := as, alloc := al, off := j * sz }
          let hit ← dm (·.eq w x (.imm j))
          acc ← dm (·.ite (8 * sz) hit v acc)
        ofRaw buf.ty acc
    | .old x => elabEAux fuel { E with final := false } x
    | .un op x =>
      if isLit e then
        match x with
        | .flit s =>
          match literalAs (.flt .float) e with
          | some v => return v
          | none => fail s!"bad float literal -{s}"
        | _ => pure ()
      let v ← elabEAux fuel E x
      match op, v.ty with
      | "-", .int w _ => pure ⟨v.ty, ← dm (·.un .neg w v.a)⟩
      | "-", .flt k => pure ⟨v.ty, ← dm (FloatBV.opq · (.fneg k) v.a)⟩
      | "~", .int w _ => pure ⟨v.ty, ← dm (·.un .not w v.a)⟩
      | "!", .bool => pure ⟨.bool, ← dm (·.not1 v.a)⟩
      | _, _ => fail s!"operator {op} on {v.ty.name}"
    | .bin op x y =>
      let (a, b) ← elabEPairAux fuel E x y
      match op with
      | "&&" | "||" =>
        unless a.ty == .bool && b.ty == .bool do fail s!"{op} on non-truth values"
        pure ⟨.bool, ← dm (if op == "&&" then (·.and1 a.a b.a) else (·.or1 a.a b.a))⟩
      | "==" | "!=" =>
        let eq ← dm (·.eq a.ty.width a.a b.a)
        if op == "==" then pure ⟨.bool, eq⟩ else pure ⟨.bool, ← dm (·.not1 eq)⟩
      | "<" | "<=" | ">" | ">=" =>
        match a.ty with
        | .int w s =>
          let (o, l, r) := match op with
            | "<" => (if s then Symb.Op.slt else .ult, a.a, b.a)
            | "<=" => (if s then Symb.Op.sle else .ule, a.a, b.a)
            | ">" => (if s then Symb.Op.slt else .ult, b.a, a.a)
            | _ => (if s then Symb.Op.sle else .ule, b.a, a.a)
          pure ⟨.bool, ← dm (·.cmp o w l r)⟩
        | .flt k => pure ⟨.bool, ← dm (FloatBV.opq · (.fcmp (fltCmp op).get! k E.ftz) a.a b.a)⟩
        | .bool => fail s!"{op} on truth values"
      | _ =>
        match a.ty with
        | .int w s =>
          let some o := intOp op s | fail s!"operator {op} on integers"
          pure ⟨a.ty, ← dm (·.bin o w a.a b.a)⟩
        | .flt k =>
          let some f := fltOp op | fail s!"operator {op} on floats"
          pure ⟨a.ty, ← dm (·.opaque (.fbin f k E.ftz) a.a b.a)⟩
        | .bool => fail s!"operator {op} on truth values"
    | .cond c x y =>
      let cv ← elabEAux fuel E c
      unless cv.ty == .bool do fail "a condition must be a truth value"
      let (a, b) ← elabEPairAux fuel E x y
      pure ⟨a.ty, ← dm (·.ite a.ty.width cv.a a.a b.a)⟩
    | .call f args =>
      match f, args with
      | "sum", [.var k, lo, hi, body] =>
        let lo ← elabENatOfAux fuel E lo
        let hi ← elabENatOfAux fuel E hi
        let mut acc : Option TV := none
        for j in [lo:hi] do
          let jty : STy := if j < 2 ^ 32 then .int 32 false else .int 64 false
          let v ← elabEAux fuel { E with vars := (k, jty, j) :: E.vars } body
          acc ← match acc, v.ty with
            | _, .bool => fail "sum of truth values"
            | none, _ => pure (some v)
            | some s, .int w _ =>
              unless s.ty == v.ty do fail s!"sum terms have different types: {s.ty.name} and {v.ty.name}"
              pure (some ⟨s.ty, ← dm (·.bin .add w s.a v.a)⟩)
            | some s, .flt k =>
              unless s.ty == v.ty do fail s!"sum terms have different types: {s.ty.name} and {v.ty.name}"
              pure (some ⟨s.ty, ← dm (·.opaque (.fbin .add k E.ftz) s.a v.a)⟩)
        match acc with
        | some s => pure s
        | none => pure (constTV (.int 32 false) 0)
      | "prod", [.var k, lo, hi, body] =>
        let lo ← elabENatOfAux fuel E lo
        let hi ← elabENatOfAux fuel E hi
        let mut acc : Option TV := none
        for j in [lo:hi] do
          let jty : STy := if j < 2 ^ 32 then .int 32 false else .int 64 false
          let v ← elabEAux fuel { E with vars := (k, jty, j) :: E.vars } body
          let .int w _ := v.ty | fail "prod of non-integers"
          acc ← match acc with
            | none => pure (some v)
            | some s =>
              unless s.ty == v.ty do fail s!"prod terms have different types: {s.ty.name} and {v.ty.name}"
              pure (some ⟨s.ty, ← dm (·.bin .mul w s.a v.a)⟩)
        match acc with
        | some s => pure s
        | none =>
          let jty : STy := if lo < 2 ^ 32 then .int 32 false else .int 64 false
          match (elabEAux fuel { E with vars := (k, jty, lo) :: E.vars } body).run default with
          | .ok (v, _) =>
            match v.ty with
            | .int _ _ => pure (constTV v.ty 1)
            | _ => fail "prod of non-integers"
          | .error _ => pure (constTV (.int 32 false) 1)
      | "min_over", [.var k, lo, hi, body] | "max_over", [.var k, lo, hi, body] =>
        let lo ← elabENatOfAux fuel E lo
        let hi ← elabENatOfAux fuel E hi
        unless lo < hi do fail s!"{f} requires a non-empty range"
        let isMin := f == "min_over"
        let mut acc : Option TV := none
        for j in [lo:hi] do
          let jty : STy := if j < 2 ^ 32 then .int 32 false else .int 64 false
          let v ← elabEAux fuel { E with vars := (k, jty, j) :: E.vars } body
          let .int w s := v.ty | fail s!"{f} of non-integers"
          acc ← match acc with
            | none => pure (some v)
            | some cur =>
              unless cur.ty == v.ty do fail s!"{f} terms have different types: {cur.ty.name} and {v.ty.name}"
              let lt ← dm (·.cmp (if s then .slt else .ult) w cur.a v.a)
              pure (some ⟨cur.ty, ← dm (if isMin then (·.ite w lt cur.a v.a) else (·.ite w lt v.a cur.a))⟩)
        match acc with
        | some r => pure r
        | none => fail s!"{f} requires a non-empty range"
      | "fma", [x, y, z] =>
        let a ← elabEAux fuel E x
        let .flt k := a.ty | fail "fma of non-floats"
        let b ← elabEAsAux fuel E a.ty y
        let c ← elabEAsAux fuel E a.ty z
        pure ⟨a.ty, ← dm (·.opaque (.fma k E.ftz) a.a b.a c.a)⟩
      | "min", [x, y] | "max", [x, y] =>
        let (a, b) ← elabEPairAux fuel E x y
        let .int w s := a.ty | fail s!"{f} of non-integers"
        let lt ← dm (·.cmp (if s then .slt else .ult) w a.a b.a)
        pure ⟨a.ty, ← dm (if f == "min" then (·.ite w lt a.a b.a) else (·.ite w lt b.a a.a))⟩
      | "select", [c, x, y] => elabEAux fuel E (.cond c x y)
      | "fabs", [x] =>
        let a ← elabEAux fuel E x
        let .flt k := a.ty | fail "fabs of a non-float"
        pure ⟨a.ty, ← dm (FloatBV.opq · (.fabs k) a.a)⟩
      | "fmin", [x, y] | "fmax", [x, y] =>
        let (a, b) ← elabEPairAux fuel E x y
        let .flt k := a.ty | fail s!"{f} of non-floats"
        pure ⟨a.ty, ← dm (FloatBV.opq · (.fminmax (f == "fmax") k E.ftz) a.a b.a)⟩
      | "fmin_nan", [x, y] | "fmax_nan", [x, y] =>
        let (a, b) ← elabEPairAux fuel E x y
        let .flt k := a.ty | fail s!"{f} of non-floats"
        pure ⟨a.ty, ← dm (fminmaxNaNDag · (f == "fmax_nan") k E.ftz a.a b.a)⟩
      | "floor", [x] | "ceil", [x] | "trunc", [x] | "rint", [x] | "round", [x] =>
        let a ← elabEAux fuel E x
        let .flt k := a.ty | fail s!"{f} of a non-float"
        pure ⟨a.ty, ← dm (·.opaque (.fround (Float.rmodeOf f) false k E.ftz) a.a)⟩
      | "saturate", [x] =>
        let a ← elabEAux fuel E x
        let .flt k := a.ty | fail "saturate of a non-float"
        pure ⟨a.ty, ← dm (FloatBV.opq · (.fsat k E.ftz) a.a)⟩
      | "sqrt", [x] =>
        let a ← elabEAux fuel E x
        let .flt k := a.ty | fail "sqrt of a non-float"
        pure ⟨a.ty, ← dm (·.opaque (.fsqrt k E.ftz) a.a)⟩
      | "bits", [x] =>
        let a ← elabEAux fuel E x
        let .flt k := a.ty | fail "bits of a non-float"
        pure ⟨.int k.bits false, a.a⟩
      | "signbit", [x] =>
        let a ← elabEAux fuel E x
        let .flt k := a.ty | fail "signbit of a non-float"
        pure ⟨.bool, ← dm (·.extract k.bits (k.bits - 1) 1 a.a)⟩
      | "bitcast", [.var t, x] =>
        let some to := STy.parse t | fail s!"bitcast: unknown target type {t}"
        let a ← elabEAux fuel E x
        unless a.ty.width == to.width do
          fail s!"bitcast width mismatch: cannot bitcast {a.ty.name} ({a.ty.width} bits) to {to.name} ({to.width} bits)"
        pure ⟨to, a.a⟩
      | "bitcast", [_, _] => fail "bitcast: first argument must be a type name"
      | t, [x] =>
        match STy.parse t with
        | some to =>
          if isLit x then
            match literalAs to x with
            | some v => return v
            | none => pure ()
          castTo E to (← elabEAux fuel E x)
        | none => fail s!"unknown function {f}"
      | _, _ => fail s!"unknown function {f} with {args.length} arguments"

/-- Two operands of one type: a literal takes the other's type. -/
private def elabEPairAux (fuel : Nat) (E : Env) (x y : Ex) : DM (TV × TV) := do
  match fuel with
  | 0 => fail "expression evaluation depth exceeded"
  | fuel + 1 =>
    if isLit x && !isLit y then
      let b ← elabEAux fuel E y
      pure (← elabEAsAux fuel E b.ty x, b)
    else
      let a ← elabEAux fuel E x
      let b ← elabEAsAux fuel E a.ty y
      pure (a, b)

private def elabEAsAux (fuel : Nat) (E : Env) (ty : STy) (x : Ex) : DM TV := do
  match fuel with
  | 0 => fail "expression evaluation depth exceeded"
  | fuel + 1 =>
    if isLit x then
      if let some v := literalAs ty x then return v
    let v ← elabEAux fuel E x
    -- a loop variable or constant takes a compatible integer type without losing signedness or range
    let v ← match x, ty with
      | .var y, .int w s => match E.vars.lookup y with
        | some (.int _ false, n) =>
          if n < 2 ^ (if s then w - 1 else w) then pure (constTV ty n) else pure v
        | some (.int vw true, n) =>
          if vw == w && s then pure v
          else if s && vw > 0 && w > 0 then
            let n := n % 2 ^ vw
            if n < 2 ^ (vw - 1) then
              if n < 2 ^ (w - 1) then pure (constTV ty n) else pure v
            else
              let mag := 2 ^ vw - n
              if mag ≤ 2 ^ (w - 1) then pure (constTV ty (2 ^ w - mag)) else pure v
          else pure v
        | _ => pure v
      | _, _ => pure v
    unless v.ty == ty do fail s!"operands of different types: {ty.name} and {v.ty.name}"
    pure v

private def elabENatOfAux (fuel : Nat) (E : Env) (x : Ex) : DM Nat := do
  match fuel with
  | 0 => fail "expression evaluation depth exceeded"
  | fuel + 1 =>
    let v ← elabEAux fuel E x
    match v.ty, v.a with
    | .int w s, .imm n =>
      let n := n % 2 ^ w
      if s && (w == 0 || n ≥ 2 ^ (w - 1)) then
        fail "a loop bound must be a non-negative integer constant"
      else pure n
    | _, _ => fail "a loop bound must be a non-negative integer constant"
end

/-- The value of a spec expression. -/
def elabE (E : Env) (e : Ex) : DM TV := elabEAux 10000 E e

def elabE.pair (E : Env) (x y : Ex) : DM (TV × TV) := elabEPairAux 10000 E x y

def elabE.elabAs (E : Env) (ty : STy) (x : Ex) : DM TV := elabEAsAux 10000 E ty x

def elabE.natOf (E : Env) (x : Ex) : DM Nat := elabENatOfAux 10000 E x

/-- The truth value of a condition, for every value of its loop variables. -/
def elabCond (E : Env) (c : Cond) : DM Arg := do
  if !E.final && c.hasOld then
    fail "old(...) is not allowed in require preconditions"
  go E c.loops
where
  go (E : Env) : List (String × Ex × Ex) → DM Arg
    | [] => do
      let v ← elabE E c.body
      unless v.ty == .bool do fail s!"not a truth value: {c.text}"
      pure v.a
    | (x, lo, hi) :: rest => do
      let lo ← elabE.natOf E lo
      let hi ← elabE.natOf E hi
      let mut acc : Arg := .imm 1
      for j in [lo:hi] do
        let jty : STy := if j < 2 ^ 32 then .int 32 false else .int 64 false
        let v ← go { E with vars := (x, jty, j) :: E.vars } rest
        acc ← dm (·.and1 acc v)
      pure acc

/-- The element values of a fixed buffer, as bytes. -/
def fixedBytes (E : Env) (b : Buf) : Except String (Option ByteArray) := do
  let some vs := b.fixed | return none
  let mut out : ByteArray := .empty
  for v in vs do
    let x ← match (elabE.elabAs E b.ty v).run default with
      | .ok (⟨_, .imm x⟩, _) => pure x
      | .ok _ => throw s!"buffer {b.name}: values must be constants"
      | .error e => throw e
    for i in [0:b.ty.size] do
      out := out.push (UInt8.ofNat (x >>> (8 * i)))
  pure (some out)

end AIRLean.Prove
