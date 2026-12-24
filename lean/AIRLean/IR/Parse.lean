import Std.Data.HashMap
import AIRLean.IR.Syntax
import AIRLean.IR.Lex
import AIRLean.IR.Dump

/-!
# AIR parser

`parseModule : ByteArray → Except Err Module` reads the textual LLVM 14 IR (typed pointers)
that Apple's Metal compiler emits, into `AIRLean.IR.Syntax`. It mirrors
`tests/air_ref/parse.py`'s `parse_module` decision for decision: the same tokens (`Lex`), the
same one-logical-line-at-a-time recursive descent, the same kernel metadata reading, so that
both produce the same canonical text (`Dump`) on every module either accepts; the differential
test is `tests/lean/test_lean_parse.py`.

Anything outside the subset is an error (`Err`, with its 1-based line), never skipped. Where
Python would accept a malformed construct by accident (a negative alignment or index, a kernel
argument without an integer position) this parser fails closed instead. Not kept: `tail`,
call-site return and argument attributes, the alignment and `syncscope` of atomics (`syncscope`
is an error), `!air.version` and `!air.language_version`.
-/

namespace AIRLean.IR.Parse
open AIRLean.IR AIRLean.IR.Lex
open AIRLean.IR.Dump (valTy)

structure Err where
  line : Nat
  msg : String
  deriving Inhabited, Repr

structure St where
  toks : Array String := #[]
  i : Nat := 0
  line : Nat := 0
  /-- Named struct bodies; an opaque struct is the empty struct here (as in Python). -/
  types : Std.HashMap String Ty := {}

abbrev P := EStateM Err St

def err {α : Type} (msg : String) : P α := do throw ⟨(← get).line, msg⟩

@[inline] def peekK (k : Nat) : P String := do
  let s ← get
  pure (s.toks.getD (s.i + k) "")

@[inline] def peek : P String := peekK 0

@[inline] def skip (k : Nat := 1) : P Unit := modify fun s => { s with i := s.i + k }

@[inline] def atEnd : P Bool := do
  let s ← get
  pure (s.i ≥ s.toks.size)

def next : P String := do
  let s ← get
  if h : s.i < s.toks.size then
    set { s with i := s.i + 1 }
    pure s.toks[s.i]
  else err "unexpected end of line"

def expect (t : String) : P Unit := do
  let k ← peek
  if k == t && !(← atEnd) then skip
  else err s!"expected '{t}' but found '{if k.isEmpty then "<eol>" else k}'"

def accept (t : String) : P Bool := do
  if (← peek) == t && !(← atEnd) then skip; pure true else pure false

/-- `tok` as a local or global name, without its sigil. -/
def nameTok (t : String) : P String := do
  let c := tb t 0
  if t.utf8ByteSize < 2 || !(c == 37 || c == 64) then err s!"expected a name, found '{t}'"
  pure (nameOf t)

def name : P String := do nameTok (← next)

def intTok : P Int := do
  let t ← next
  match int? t with
  | some v => pure v
  | none => err s!"expected integer, found '{t}'"

def natTok : P Nat := do
  let v ← intTok
  if v < 0 then err s!"negative number {v}" else pure v.toNat

/-- Consume a balanced `( )`, `{ }`, `[ ]` or `< >` group; its tokens joined by spaces. -/
def balanced : P String := do
  let start := (← get).i
  let opn ← next
  let close ← match opn with
    | "(" => pure ")" | "{" => pure "}" | "[" => pure "]" | "<" => pure ">"
    | _ => err s!"expected a bracket, found '{opn}'"
  let mut depth := 1
  while depth > 0 do
    let t ← next
    if t == opn then depth := depth + 1
    else if t == close then depth := depth - 1
  let s ← get
  pure (" ".intercalate (s.toks.extract start s.i).toList)

def joinFrom (start : Nat) : P String := do
  let s ← get
  pure (" ".intercalate (s.toks.extract start s.i).toList)

/-! ## Tables -/

def ordering? : String → Option Ordering
  | "unordered" => some .unordered | "monotonic" => some .monotonic
  | "acquire" => some .acquire | "release" => some .release | "acq_rel" => some .acq_rel
  | "seq_cst" => some .seq_cst | _ => none

def rmw? : String → Option RmwOp
  | "xchg" => some .xchg | "add" => some .add | "sub" => some .sub | "and" => some .and
  | "nand" => some .nand | "or" => some .or | "xor" => some .xor | "max" => some .max
  | "min" => some .min | "umax" => some .umax | "umin" => some .umin | "fadd" => some .fadd
  | "fsub" => some .fsub | "fmax" => some .fmax | "fmin" => some .fmin | _ => none

def fmf : List String := ["nnan", "ninf", "nsz", "arcp", "contract", "afn", "reassoc", "fast"]
def intFlags : List String := ["nuw", "nsw", "exact"]

def typeWords : List String :=
  ["void", "label", "metadata", "half", "bfloat", "float", "double", "x86_fp80", "fp128",
   "ppc_fp128", "x86_mmx", "x86_amx", "token", "ptr", "opaque"]

def valueKw (t : String) : Bool :=
  ["true", "false", "null", "undef", "poison", "zeroinitializer", "none", "getelementptr",
   "blockaddress", "dso_local_equivalent", "no_cfi", "asm", "select", "icmp", "fcmp",
   "extractelement", "insertelement", "shufflevector", "extractvalue", "insertvalue",
   "fneg"].contains t || (binop? t).isSome || (castop? t).isSome

def attrStop : List String :=
  ["section", "partition", "comdat", "gc", "prefix", "prologue", "personality", "to", "x",
   "label", "addrspace"]

def isTypeStart (t : String) : Bool :=
  let c := tb t 0
  c == 37 || c == 123 || c == 91 || c == 60 || typeWords.contains t || (c == 105 && digitsFrom t 1)

def cmpTy : Ty → Ty
  | .vec n _ => .vec n (.int 1)
  | _ => .int 1

/-! ## Types -/

def resolve (t : Ty) : P Ty := do
  match t with
  | .named n =>
    match (← get).types.get? n with
    | some s => pure s
    | none => err s!"undefined type %{n}"
  | t => pure t

def parseFuel : P Nat := do
  let s ← get
  pure ((s.toks.size - s.i) * 4 + 64)

mutual
def tyAux (fuel : Nat) : P Ty := do
  match fuel with
  | 0 => err "type nesting depth exceeded"
  | fuel + 1 =>
    let t ← next
    let c := tb t 0
    let base ←
      if c == 105 && digitsFrom t 1 then
        let w := (slice t 1 t.utf8ByteSize).toNat!
        if t.utf8ByteSize - 1 > 8 || w == 0 || w > 2 ^ 23 then err s!"bad integer type '{t}'"
        pure (Ty.int w)
      else if c == 37 then pure (Ty.named (← nameTok t))
      else if let some k := fkind? t then pure (Ty.float k)
      else if t == "void" then pure .void
      else if t == "{" then structBodyAux fuel false
      else if t == "<" then
        if (← peek) == "{" then
          skip
          let s ← structBodyAux fuel true
          expect ">"
          pure s
        else
          let n ← natTok
          if (← peek) == "vscale" then err "scalable vectors are not supported"
          expect "x"
          let e ← tyAux fuel
          expect ">"
          pure (.vec n e)
      else if t == "[" then
        let n ← natTok
        expect "x"
        let e ← tyAux fuel
        expect "]"
        pure (.arr n e)
      else if t == "label" then pure .label
      else if t == "metadata" then pure .metadata
      else if t == "ptr" then
        err "opaque pointer type 'ptr' is not supported (expected LLVM 14 typed pointers)"
      else err s!"unknown type '{t}'"
    suffixAux fuel base

def suffixAux (fuel : Nat) (base : Ty) : P Ty := do
  match fuel with
  | 0 => err "type nesting depth exceeded"
  | fuel + 1 =>
    let k ← peek
    if k == "*" then
      skip
      suffixAux fuel (.ptr base 0)
    else if k == "addrspace" && (← peekK 1) == "(" && digitsFrom (← peekK 2) 0 && (← peekK 3) == ")"
        && (← peekK 4) == "*" then
      let a := (← peekK 2).toNat!
      skip 5
      suffixAux fuel (.ptr base a)
    else if k == "(" then
      skip
      let mut ps := #[]
      let mut va := false
      if !(← accept ")") then
        repeat
          if ← accept "..." then va := true else ps := ps.push (← tyAux fuel)
          if ← accept ")" then break
          expect ","
      suffixAux fuel (.func base ps.toList va)
    else pure base

def structBodyAux (fuel : Nat) (packed : Bool) : P Ty := do
  match fuel with
  | 0 => err "type nesting depth exceeded"
  | fuel + 1 =>
    let mut fs := #[]
    if !(← accept "}") then
      repeat
        fs := fs.push (← tyAux fuel)
        if ← accept "}" then break
        expect ","
    pure (.struct fs.toList packed)
end

def ty : P Ty := do tyAux (← parseFuel)
def suffix (base : Ty) : P Ty := do suffixAux (← parseFuel) base
def structBody (packed : Bool) : P Ty := do structBodyAux (← parseFuel) packed

/-! ## Attributes and metadata operands -/

/-- Parameter / return / function attributes, raw (`_P.attrs`). -/
def attrs : P (List String) := do
  let mut out := #[]
  repeat
    if ← atEnd then break
    let k ← peek
    let c := tb k 0
    if c == 34 then
      skip
      if (← peek) == "=" && (← peekK 1) != "" then
        let v ← peekK 1
        skip 2
        out := out.push (k ++ "=" ++ v)
      else out := out.push k
    else if c == 35 then
      skip
      out := out.push k
    else if (isAlpha c || c == 95) && !k.contains '"' && !valueKw k && !attrStop.contains k
        && !isTypeStart k && !((c == 115 || c == 117) && tb k 1 == 48 && tb k 2 == 120) then
      skip
      let nk ← peek
      if nk == "(" then
        out := out.push (k ++ (← balanced).replace " " "")
      else if ["align", "cc", "alignstack"].contains k && isDigit (tb nk 0) then
        skip
        out := out.push (k ++ " " ++ nk)
      else out := out.push k
    else break
  pure out.toList

/-- A metadata operand (`!N`, `!"s"`, `!{...}`, `!DIFoo(...)`), its tokens joined by spaces. -/
def mdOperandText : P String := do
  let start := (← get).i
  let t ← next
  if t == "!" then
    if (← peek) != "{" then err "malformed metadata operand"
    discard balanced
  else if tb t 0 == 33 && (← peek) == "(" then discard balanced
  else if tb t 0 != 33 then err s!"expected metadata, found '{t}'"
  joinFrom start

/-- Trailing `, align N` (when allowed) and `, !name <md>` attachments: the last alignment and
the attachments in order (a repeated name keeps its first place and last text). -/
def mdTail (opname : String) (allowAlign : Bool) : P (Option Nat × List (String × String)) := do
  let mut al := none
  let mut md : Array (String × String) := #[]
  repeat
    if ← atEnd then break
    let t ← peek
    let k ← peekK 1
    if t != "," || k == "" then err s!"unexpected trailing token '{t}' in '{opname}'"
    if k == "align" && allowAlign then
      skip 2
      al := some (← natTok)
    else if tb k 0 == 33 && k.utf8ByteSize > 1 && tb k 1 != 34 then
      skip 2
      let key := slice k 1 k.utf8ByteSize
      let txt ← mdOperandText
      md := match md.findIdx? (·.1 == key) with
        | some j => md.set! j (key, txt)
        | none => md.push (key, txt)
    else err s!"unexpected trailing operand '{k}' in '{opname}'"
  pure (al, md.toList)

/-! ## Values -/

/-- A parsed metadata item: Python's `None`, `str` (strings and raw specialized nodes alike),
`MDRef`, `list` and typed values. -/
inductive MD where
  | null
  | str (s : String)
  | ref (n : Nat)
  | tuple (items : Array MD)
  | val (v : Value)
  deriving Inhabited

def floatBits (tok : String) (k : FKind) : P Nat := do
  let kn := Dump.fkind k
  let d ← if tb tok 0 == 48 && tb tok 1 == 120 then
      let p := tb tok 2
      if p == 75 || p == 76 || p == 77 then err s!"unsupported 80/128-bit float literal {tok}"
      if p == 72 || p == 82 then
        let want := if p == 72 then FKind.half else FKind.bfloat
        if k != want then err s!"float literal {tok} is not valid for type {kn}"
        let b := (hexNat? (slice tok 3 tok.utf8ByteSize)).getD 0
        if b ≥ 2 ^ 16 then err s!"float literal {tok} too wide"
        return b
      let d := (hexNat? (slice tok 2 tok.utf8ByteSize)).getD 0
      if d ≥ 2 ^ 64 then err s!"hex double literal {tok} too wide"
      pure d
    else match decimalBits? tok with
      | some d => pure d
      | none => err s!"bad float literal {tok}"
  let r := match k with
    | .double => some d
    | .float => narrow? d 8 23
    | .half => narrow? d 5 10
    | .bfloat => narrow? d 8 7
  match r with
  | some b => pure b
  | none => err s!"float literal {tok} not exactly representable as {kn}"

def num (t : String) (tyv : Ty) : P Value := do
  match tyv with
  | .int _ =>
    match int? t with
    | some v => pure (.int tyv v)
    | none => err s!"bad integer literal '{t}' for {Dump.ty tyv}"
  | .float k => pure (.float tyv (← floatBits t k))
  | _ => err s!"numeric literal '{t}' for non-numeric type {Dump.ty tyv}"

def cstring (t : String) (tyv : Ty) : P Value := do
  let b := t.toUTF8
  let e := b.size - 1
  let mut out : Array Nat := #[]
  let mut j := 2
  while j < e do
    let c := b.get! j
    if c == 92 then
      if byteAt b (j + 1) e == 92 then
        out := out.push 92
        j := j + 2
      else
        let x := byteAt b (j + 1) e
        let y := byteAt b (j + 2) e
        if !(isHex x && isHex y) then err s!"bad escape in string constant {t}"
        out := out.push ((hexNat? (slice t (j + 1) (j + 3))).getD 0)
        j := j + 3
    else
      out := out.push c.toNat
      j := j + 1
  match tyv with
  | .arr n _ =>
    if n != out.size then
      err s!"string constant of length {out.size} does not match type {Dump.ty tyv}"
  | _ => err s!"string constant of length {out.size} does not match type {Dump.ty tyv}"
  pure (.agg tyv (out.toList.map fun (v : Nat) => Value.int (.int 8) (Int.ofNat v)))

/-- `_P.gep_type`: the result type of a `getelementptr` over `src` with operands `args`. -/
def gepType (src : Ty) (args : List Value) : P Ty := do
  let mut cur := src
  for v in args.drop 2 do
    cur ← resolve cur
    match cur with
    | .struct fs _ =>
      match v with
      | .int _ k =>
        if k < 0 || k ≥ fs.length then err s!"getelementptr struct index {k} out of range"
        cur := fs[k.toNat]!
      | _ => err "getelementptr struct index must be a constant integer"
    | .arr _ e | .vec _ e => cur := e
    | t => err s!"getelementptr indexes into non-aggregate type {Dump.ty t}"
  let (bt, vn0) := match valTy (args.headD default) with
    | .vec n e => (e, n)
    | t => (t, 0)
  let mut vn := vn0
  for v in args.drop 1 do
    if let .vec n _ := valTy v then vn := n
  match bt with
  | .ptr _ a =>
    let r := Ty.ptr cur a
    pure (if vn != 0 then .vec vn r else r)
  | t => err s!"getelementptr base is not a pointer: {Dump.ty t}"

mutual
def tvAux (fuel : Nat) : P Value := do
  match fuel with
  | 0 => err "value nesting depth exceeded"
  | fuel + 1 => valueAux fuel (← ty)

def valueAux (fuel : Nat) (tyv : Ty) : P Value := do
  match fuel with
  | 0 => err "value nesting depth exceeded"
  | fuel + 1 =>
    let t ← next
    let c := tb t 0
    if c == 37 then return .local (← nameTok t) tyv
    if c == 64 then return .global (← nameTok t) tyv
    if isDigit c || c == 45 || c == 43 then return ← num t tyv
    if t == "undef" then return .undef tyv
    if t == "poison" then return .poison tyv
    if t == "zeroinitializer" then return .zero tyv
    if t == "null" then
      match tyv with
      | .ptr .. => return .null tyv
      | _ => err s!"null constant of non-pointer type {Dump.ty tyv}"
    if t == "true" || t == "false" then
      if tyv != .int 1 then err s!"boolean constant of type {Dump.ty tyv}"
      return .int tyv (if t == "true" then 1 else 0)
    if t == "<" then
      if (← peek) == "{" then
        skip
        let es ← aggElemsAux fuel "}"
        expect ">"
        return .agg tyv es
      return .agg tyv (← aggElemsAux fuel ">")
    if t == "[" then return .agg tyv (← aggElemsAux fuel "]")
    if t == "{" then return .agg tyv (← aggElemsAux fuel "}")
    if c == 99 && tb t 1 == 34 then return ← cstring t tyv
    if (c == 115 || c == 117) && tb t 1 == 48 && tb t 2 == 120 then
      let .int bits := tyv | err s!"integer literal {t} for type {Dump.ty tyv}"
      let some v := hexNat? (slice t 3 t.utf8ByteSize) | err s!"bad integer literal '{t}'"
      if bits == 0 || v ≥ 2 ^ bits then err s!"integer literal '{t}' out of range for {Dump.ty tyv}"
      let v : Int := if c == 115 && v ≥ 2 ^ (bits - 1) then v - 2 ^ bits else v
      return .int tyv v
    if (castop? t).isSome || t == "getelementptr" || (binop? t).isSome || t == "icmp"
        || t == "fcmp" || t == "select" then
      return ← constexprAux fuel t
    if valueKw t then err s!"unsupported constant '{t}'"
    err s!"unexpected token '{t}' where a value of type {Dump.ty tyv} was expected"

def aggElemsAux (fuel : Nat) (close : String) : P (List Value) := do
  match fuel with
  | 0 => err "value nesting depth exceeded"
  | fuel + 1 =>
    let mut es := #[]
    if !(← accept close) then
      repeat
        es := es.push (← tvAux fuel)
        if ← accept close then break
        expect ","
    pure es.toList

def constexprAux (fuel : Nat) (op : String) : P Value := do
  match fuel with
  | 0 => err "value nesting depth exceeded"
  | fuel + 1 =>
    if (castop? op).isSome then
      expect "("
      let v ← tvAux fuel
      expect "to"
      let dst ← ty
      expect ")"
      return .cexpr dst (.cast op v)
    if op == "getelementptr" then
      let inb ← accept "inbounds"
      expect "("
      let src ← ty
      expect ","
      let base ← tvAux fuel
      let mut idx := #[]
      while ← accept "," do
        if (← peek) == "inrange" then err "getelementptr 'inrange' is not supported"
        idx := idx.push (← tvAux fuel)
      expect ")"
      let rty ← gepType src (base :: idx.toList)
      return .cexpr rty (.gep src inb base idx.toList)
    if op == "icmp" || op == "fcmp" then
      let p ← next
      expect "("
      let a ← tvAux fuel
      expect ","
      let b ← tvAux fuel
      expect ")"
      if op == "icmp" then
        let some p := icmp? p | err s!"unknown icmp predicate '{p}'"
        return .cexpr (cmpTy (valTy a)) (.icmp p a b)
      let some p := fcmp? p | err s!"unknown fcmp predicate '{p}'"
      return .cexpr (cmpTy (valTy a)) (.fcmp p a b)
    if op == "select" then
      expect "("
      let c ← tvAux fuel
      expect ","
      let a ← tvAux fuel
      expect ","
      let b ← tvAux fuel
      expect ")"
      return .cexpr (valTy a) (.select c a b)
    let some bop := binop? op | err s!"unsupported constant '{op}'"
    let mut fl := #[]
    while intFlags.contains (← peek) do
      let f ← next
      if !fl.contains f then fl := fl.push f
    expect "("
    let a ← tvAux fuel
    expect ","
    let b ← tvAux fuel
    expect ")"
    return .cexpr (valTy a) (.bin bop (fl.qsort (· < ·)).toList a b)
end

def tv : P Value := do tvAux (← parseFuel)
def value (tyv : Ty) : P Value := do valueAux (← parseFuel) tyv
def aggElems (close : String) : P (List Value) := do aggElemsAux (← parseFuel) close
def constexpr (op : String) : P Value := do constexprAux (← parseFuel) op

mutual
private def mdItemAux (fuel : Nat) : P MD := do
  match fuel with
  | 0 => err "metadata nesting depth exceeded"
  | fuel + 1 =>
    let t ← peek
    if t == "null" then skip; return .null
    if tb t 0 == 33 && tb t 1 == 34 then
      skip
      return .str (unesc (slice t 2 (t.utf8ByteSize - 1)))
    if t == "!" then
      skip
      expect "{"
      return .tuple (← mdTupleBodyAux fuel)
    if tb t 0 == 33 then
      if digitsFrom t 1 then
        skip
        return .ref (slice t 1 t.utf8ByteSize).toNat!
      return .str (← mdOperandText)
    return .val (← tv)

private def mdTupleBodyAux (fuel : Nat) : P (Array MD) := do
  match fuel with
  | 0 => err "metadata nesting depth exceeded"
  | fuel + 1 =>
    let mut items := #[]
    if !(← accept "}") then
      repeat
        items := items.push (← mdItemAux fuel)
        if ← accept "}" then break
        expect ","
    pure items
end

/-- One element of a generic metadata tuple (`_P.md_item`). -/
def mdItem : P MD := do mdItemAux (← parseFuel)

def mdTupleBody : P (Array MD) := do mdTupleBodyAux (← parseFuel)

/-! ## Instructions -/

/-- Flags from `allowed`, without repeats, sorted (a set, as in Python). -/
def flagsFrom (allowed : List String) : P Flags := do
  let mut fl := #[]
  while allowed.contains (← peek) do
    let f ← next
    if !fl.contains f then fl := fl.push f
  pure (fl.qsort (· < ·)).toList

def scopeOrderings (n : Nat) : P (List Ordering) := do
  if (← peek) == "syncscope" then err "atomic syncscope is not supported"
  let mut ords := #[]
  for _ in [0:n] do
    let o ← next
    let some o := ordering? o | err s!"unknown atomic ordering '{o}'"
    ords := ords.push o
  pure ords.toList

/-- `,` followed by a token not starting with `!`. -/
def commaOperand : P Bool := do
  pure ((← peek) == "," && !(← peekK 1).isEmpty && tb (← peekK 1) 0 != 33)

/-- The callee of an indirect call `call T %f(args)`: the call is one of this name with `%f`
first among its arguments, which no evaluator models (a run that reaches it stops: "cannot
check"), so that the rest of the module can be checked. The calls through
recorded visible function tables are made direct before (lean/AIRLean/IR/Devirt.lean). -/
def indirectCallee : String := "airlean.indirect_call"

def callInstr (res : Option String) : P Instr := do
  let line := (← get).line
  let fl ← flagsFrom fmf
  discard attrs                                  -- calling convention and return attributes
  if (← peek) == "addrspace" then err "call with explicit addrspace is not supported"
  let rty ← ty
  let ck ← peek
  let mut fnPtr : Option Value := none
  let callee ←
    if tb ck 0 == 64 then skip; nameTok ck
    else if tb ck 0 == 37 then
      skip
      fnPtr := some (.local (← nameTok ck) .void)
      pure indirectCallee
    else if ck == "asm" then err "inline asm is not supported"
    else if (castop? ck).isSome then
      skip
      let mut inner ← constexpr ck
      repeat
        match inner with
        | .cexpr _ (.cast _ v) => inner := v
        | _ => break
      match inner with
      | .global n _ => pure n
      | _ => err "call through a constant expression that is not a cast of a function"
    else err s!"unsupported callee '{ck}'"
  expect "("
  let mut args := #[]
  if !(← accept ")") then
    repeat
      if (← peek) == "metadata" then
        skip
        if tb (← peek) 0 == 33 then args := args.push (.md (← mdOperandText))
        else
          let start := (← get).i
          discard tv
          args := args.push (.md (← joinFrom start))
      else
        let aty ← ty
        discard attrs
        args := args.push (← value aty)
      if ← accept ")" then break
      expect ","
  let fattrs ← attrs
  if (← peek) == "[" then err "call operand bundles are not supported"
  let (fnTy, ret) := match rty with
    | .func r _ _ => (rty, r)
    | _ => (Ty.func rty (args.toList.map valTy) false, rty)
  let isVoid := ret == .void
  if isVoid && res.isSome then err "void call cannot have a result"
  let (_, md) ← mdTail "call" false
  let all := match fnPtr with
    | some (.local f _) => #[Value.local f (.ptr fnTy 0)] ++ args
    | _ => args
  pure { res := if isVoid then none else res, ty := if isVoid then .void else ret,
         op := .call callee fnTy all.toList fattrs, flags := fl, md, line }

def indices : P (List Nat) := do
  let mut idx := #[]
  while ← commaOperand do
    skip
    idx := idx.push (← natTok)
  if idx.isEmpty then err "missing aggregate indices"
  pure idx.toList

def aggIndexType (t : Ty) (idx : List Nat) : P Ty := do
  let mut t := t
  for k in idx do
    t ← resolve t
    match t with
    | .struct fs _ =>
      if k ≥ fs.length then err s!"aggregate index {k} out of range for {Dump.ty t}"
      t := fs[k]!
    | .arr _ e => t := e
    | _ => err s!"aggregate index into non-aggregate {Dump.ty t}"
  pure t

/-- The instruction after `%res =` (or the whole line), without its trailing attachments. -/
def instrCore (op : String) : P (Ty × Op × Flags) := do
  if let some bop := binop? op then
    let fl ← flagsFrom (if tb op 0 == 102 then fmf else intFlags)
    let t ← ty
    let a ← value t
    expect ","
    let b ← value t
    return (t, .bin bop a b, fl)
  if let some cop := castop? op then
    let v ← tv
    expect "to"
    let t ← ty
    return (t, .cast cop v t, [])
  match op with
  | "fneg" =>
    let fl ← flagsFrom fmf
    let v ← tv
    pure (valTy v, .fneg v, fl)
  | "freeze" =>
    let v ← tv
    pure (valTy v, .freeze v, [])
  | "icmp" | "fcmp" =>
    let fl ← if op == "fcmp" then flagsFrom fmf else pure []
    let p ← next
    let t ← ty
    let mkOp ← if op == "icmp" then
        match icmp? p with
        | some p => pure (fun a b => Op.icmp p a b)
        | none => err s!"unknown icmp predicate '{p}'"
      else match fcmp? p with
        | some p => pure (fun a b => Op.fcmp p a b)
        | none => err s!"unknown fcmp predicate '{p}'"
    let a ← value t
    expect ","
    let b ← value t
    pure (cmpTy t, mkOp a b, fl)
  | "select" =>
    let fl ← flagsFrom fmf
    let c ← tv
    expect ","
    let a ← tv
    expect ","
    let b ← tv
    pure (valTy a, .select c a b, fl)
  | "phi" =>
    let fl ← flagsFrom fmf
    let t ← ty
    let mut inc := #[]
    repeat
      expect "["
      let v ← value t
      expect ","
      let l ← next
      if tb l 0 != 37 then err s!"bad phi label '{l}'"
      expect "]"
      inc := inc.push (v, ← nameTok l)
      if (← peek) == "," && (← peekK 1) == "[" then skip else break
    pure (t, .phi inc.toList, fl)
  | "getelementptr" =>
    let fl ← flagsFrom ["inbounds"]
    let src ← ty
    expect ","
    let base ← tv
    let mut idx := #[]
    while ← commaOperand do
      skip
      if (← peek) == "inrange" then err "getelementptr 'inrange' is not supported"
      idx := idx.push (← tv)
    pure (← gepType src (base :: idx.toList), .gep src base idx.toList, fl)
  | "load" =>
    if (← peek) == "atomic" then err "atomic load is not supported"
    let fl ← flagsFrom ["volatile"]
    let t ← ty
    expect ","
    let p ← tv
    pure (t, .load t p none, fl)
  | "store" =>
    if (← peek) == "atomic" then err "atomic store is not supported"
    let fl ← flagsFrom ["volatile"]
    let v ← tv
    expect ","
    let p ← tv
    pure (.void, .store v p none, fl)
  | "alloca" =>
    let fl ← flagsFrom ["inalloca", "swifterror"]
    let aty ← ty
    let mut count := none
    let mut al := none
    let mut asp := 0
    while ← commaOperand do
      skip
      let k ← peek
      if k == "align" then
        skip
        al := some (← natTok)
      else if k == "addrspace" then
        skip
        expect "("
        asp ← natTok
        expect ")"
      else
        if count.isSome then err "alloca with more than one count"
        count := some (← tv)
    pure (.ptr aty asp, .alloca aty count al, fl)
  | "br" =>
    if ← accept "label" then return (.void, .br (← name), [])
    let c ← tv
    expect ","
    expect "label"
    let t ← name
    expect ","
    expect "label"
    let f ← name
    pure (.void, .condbr c t f, [])
  | "switch" =>
    let c ← tv
    expect ","
    expect "label"
    let d ← name
    expect "["
    let mut cases := #[]
    while !(← accept "]") do
      let v ← tv
      let .int _ k := v | err "switch case value is not an integer constant"
      expect ","
      expect "label"
      cases := cases.push (k, ← name)
    pure (.void, .switch c d cases.toList, [])
  | "ret" =>
    if ← accept "void" then return (.void, .ret none, [])
    pure (.void, .ret (some (← tv)), [])
  | "unreachable" => pure (.void, .unreachable, [])
  | "extractelement" =>
    let v ← tv
    expect ","
    let i ← tv
    let .vec _ e := valTy v | err "extractelement of non-vector"
    pure (e, .extractelement v i, [])
  | "insertelement" =>
    let v ← tv
    expect ","
    let e ← tv
    expect ","
    let i ← tv
    pure (valTy v, .insertelement v e i, [])
  | "shufflevector" =>
    let a ← tv
    expect ","
    let b ← tv
    expect ","
    let mty ← ty
    let .vec n _ := mty | err "shufflevector mask is not a vector"
    let k ← next
    let mask ← if k == "zeroinitializer" then pure (List.replicate n (some 0))
      else if k == "undef" || k == "poison" then pure (List.replicate n none)
      else if k == "<" then do
        let mut m : Array (Option Nat) := #[]
        repeat
          discard ty
          let e ← next
          if e == "undef" || e == "poison" then m := m.push none
          else match int? e with
            | some v => if v < 0 then err s!"bad shufflevector mask element '{e}'" else m := m.push (some v.toNat)
            | none => err s!"bad shufflevector mask element '{e}'"
          if ← accept ">" then break
          expect ","
        if m.size != n then err "shufflevector mask length mismatch"
        pure m.toList
      else err s!"unsupported shufflevector mask '{k}'"
    let .vec _ e := valTy a | err "shufflevector of non-vector"
    pure (.vec mask.length e, .shufflevector a b mask, [])
  | "extractvalue" =>
    let a ← tv
    let idx ← indices
    pure (← aggIndexType (valTy a) idx, .extractvalue a idx, [])
  | "insertvalue" =>
    let a ← tv
    expect ","
    let e ← tv
    let idx ← indices
    discard (aggIndexType (valTy a) idx)
    pure (valTy a, .insertvalue a e idx, [])
  | "atomicrmw" =>
    let fl ← flagsFrom ["volatile"]
    let r ← next
    let some rop := rmw? r | err s!"unknown atomicrmw operation '{r}'"
    let p ← tv
    expect ","
    let v ← tv
    let ords ← scopeOrderings 1
    pure (valTy v, .atomicrmw rop p v (ords.headD .seq_cst), fl)
  | "cmpxchg" =>
    let fl ← flagsFrom ["weak", "volatile"]
    let p ← tv
    expect ","
    let c ← tv
    expect ","
    let n ← tv
    let ords ← scopeOrderings 2
    pure (.struct [valTy c, .int 1] false,
          .cmpxchg p c n (ords.headD .seq_cst) (ords.getD 1 .seq_cst) (fl.contains "weak"), fl)
  | "fence" =>
    let ords ← scopeOrderings 1
    pure (.void, .fence (ords.headD .seq_cst), [])
  | _ => err s!"unsupported instruction '{op}'"

def instr (res : Option String) : P Instr := do
  let line := (← get).line
  let op ← next
  if op == "tail" || op == "musttail" || op == "notail" then
    expect "call"
    return ← callInstr res
  if op == "call" then return ← callInstr res
  let (t, o, fl) ← instrCore op
  let allowAlign := ["load", "store", "alloca", "atomicrmw", "cmpxchg"].contains op
  let (al, md) ← mdTail (match o with | .condbr .. => "condbr" | _ => op) allowAlign
  let o := match o, al with
    | .load t p _, some a => .load t p (some a)
    | .store v p _, some a => .store v p (some a)
    | .alloca t c _, some a => .alloca t c (some a)
    | o, _ => o
  let res := match o with
    | .store .. | .br .. | .condbr .. | .switch .. | .ret .. | .unreachable | .fence .. => none
    | _ => res
  pure { res, ty := t, op := o, flags := fl, md, line }

/-- Match the exact empty volatile inline-asm compiler barrier
`[tail|musttail|notail] call void asm sideeffect "", ""() [attrs] [, !md ...]`
emitted by Naga/wgpu and Tint WebGPU Metal AIR to prevent bounds-check hoisting.
Returns `none` on any other instruction so non-empty inline asm still fails closed
with `"inline asm is not supported"`. -/
def emptyAsmBarrier? : P (Option Instr) := do
  let s0 ← get
  let line := s0.line
  let mut k := s0.i
  let t0 := s0.toks.getD k ""
  if t0 == "tail" || t0 == "musttail" || t0 == "notail" then
    k := k + 1
  if s0.toks.getD k "" == "call"
      && s0.toks.getD (k + 1) "" == "void"
      && s0.toks.getD (k + 2) "" == "asm"
      && s0.toks.getD (k + 3) "" == "sideeffect"
      && s0.toks.getD (k + 4) "" == "\"\""
      && s0.toks.getD (k + 5) "" == ","
      && s0.toks.getD (k + 6) "" == "\"\""
      && s0.toks.getD (k + 7) "" == "("
      && s0.toks.getD (k + 8) "" == ")" then
    set { s0 with i := k + 9 }
    let fattrs ← attrs
    if (← peek) == "[" then err "call operand bundles are not supported"
    let (_, md) ← mdTail "call" false
    pure (some {
      res := none,
      ty := .void,
      op := .call "llvm.dbg.asm_barrier" (.func .void [] false) [] fattrs,
      flags := [],
      md,
      line
    })
  else
    pure none

/-- A whole instruction line (`_parse_instr_toks`). -/
def instrLine : P Instr := do
  let s ← get
  if s.toks.size > 1 && s.toks[1]! == "=" then
    let r := s.toks[0]!
    if tb r 0 != 37 then err s!"bad result name '{r}'"
    let res ← nameTok r
    skip 2
    instr (some res)
  else
    if let some ins ← emptyAsmBarrier? then pure ins
    else instr none

/-! ## Top-level entities -/

def typeDef : P (String × Option Ty) := do
  let n ← name
  expect "="
  expect "type"
  let t ← if ← accept "opaque" then pure none
    else if (← peek) == "{" then skip; some <$> structBody false
    else if (← peek) == "<" && (← peekK 1) == "{" then
      skip 2
      let s ← structBody true
      expect ">"
      pure (some s)
    else err "unsupported named type definition (only struct types are supported)"
  if !(← atEnd) then err s!"trailing tokens in type definition: '{← peek}'"
  pure (n, t)

def globalSkip : List String :=
  ["private", "internal", "available_externally", "linkonce", "weak", "common", "appending",
   "extern_weak", "linkonce_odr", "weak_odr", "external", "dso_local", "dso_preemptable",
   "default", "hidden", "protected", "dllimport", "dllexport", "unnamed_addr",
   "local_unnamed_addr"]

def linkages : List String :=
  ["private", "internal", "available_externally", "linkonce", "weak", "common", "appending",
   "extern_weak", "linkonce_odr", "weak_odr", "external"]

/-- `t[1:-1]` (Python, by characters), unescaped: a `section "..."` operand. -/
def unquote (t : String) : String :=
  unesc (String.ofList ((t.toList.drop 1).dropLast))

def globalDef : P GlobalVar := do
  let line := (← get).line
  let n ← name
  expect "="
  let mut linkage := ""
  let mut asp := 0
  let mut ext := false
  let mut k := ""
  repeat
    k ← next
    if globalSkip.contains k then
      if linkages.contains k then linkage := k
    else if k == "addrspace" then
      expect "("
      asp ← natTok
      expect ")"
    else if k == "externally_initialized" then ext := true
    else if k == "global" || k == "constant" then break
    else if k == "alias" || k == "ifunc" then err s!"global {k} is not supported"
    else if k == "thread_local" then err "thread_local globals are not supported"
    else err s!"unexpected token '{k}' in global definition"
  let t ← ty
  let init ← if !(← atEnd) && (← peek) != "," then some <$> value t else pure none
  let mut sect := none
  let mut align := none
  while !(← atEnd) do
    expect ","
    let a ← next
    if a == "section" then sect := some (unquote (← next))
    else if a == "align" then align := some (← natTok)
    else if a == "partition" then discard next
    else if a == "comdat" then
      if (← peek) == "(" then discard balanced
    else if tb a 0 == 33 then discard mdOperandText
    else err s!"unexpected global attribute '{a}'"
  pure { name := n, ty := t, as := asp, init, isConst := k == "constant", linkage, align, line,
         sect, externallyInitialized := ext }

/-- A `define` / `declare` line: the function without its body and the number of its first
unnamed body value. -/
def fnHeader : P (Function × Nat) := do
  let line := (← get).line
  let isDef := (← next) == "define"
  discard attrs                                  -- linkage, visibility, cconv, return attrs
  let ret ← ty
  let nt ← next
  if tb nt 0 != 64 then err s!"expected function name, found '{nt}'"
  let fname ← nameTok nt
  expect "("
  let mut params := #[]
  let mut num := 0
  let mut vararg := false
  if !(← accept ")") then
    repeat
      if ← accept "..." then
        expect ")"
        if isDef then err "variadic function definitions are not supported"
        vararg := true
        break
      let pty ← ty
      let pattrs ← attrs
      let pn ← peek
      let pname ← if tb pn 0 == 37 then
          skip
          let n ← nameTok pn
          if digitsFrom n 0 then num := n.toNat! + 1
          pure n
        else
          num := num + 1
          pure (toString (num - 1))
      params := params.push { ty := pty, name := pname, attrs := pattrs : Param }
      if ← accept ")" then break
      expect ","
  let mut fattrs : Array String := if vararg then #["..."] else #[]
  let mut sect := none
  while !(← atEnd) do
    let k ← peek
    if k == "{" then
      skip
      if !(← atEnd) then err "unexpected tokens after '{' in function header"
      break
    if k == "section" then
      skip
      sect := some (unquote (← next))
    else if k == "addrspace" then
      skip
      discard balanced
    else if ["prefix", "prologue", "personality"].contains k then
      err s!"function '{k}' data is not supported"
    else if k == "gc" then skip 2
    else if k == "comdat" then
      skip
      if (← peek) == "(" then discard balanced
    else if tb k 0 == 33 && tb k 1 != 34 then
      skip
      discard mdOperandText
    else
      let a ← attrs
      if a.isEmpty then err s!"unexpected token '{k}' in function header"
      fattrs := fattrs ++ a.toArray
  pure ({ name := fname, ret, params := params.toList, blocks := #[], attrs := fattrs.toList,
          sect, line }, num)

/-! ## Kernel metadata -/

/-- Python's iteration over a node: a tuple's items, a raw text's characters. -/
def MD.items : MD → Array MD
  | .tuple xs => xs
  | .str s => s.toList.toArray.map fun c => .str (String.singleton c)
  | _ => #[]

def MD.isStr : MD → Bool
  | .str _ => true
  | _ => false

private def MD.renderAux (fuel : Nat) (m : MD) : String :=
  match fuel with
  | 0 => "..."
  | fuel + 1 =>
    match m with
    | .null => "null"
    | .str s => s
    | .ref n => s!"!{n}"
    | .tuple xs => "!{" ++ ", ".intercalate (xs.toList.map (MD.renderAux fuel)) ++ "}"
    | .val v => Dump.value v

/-- A metadata item as Python's `str()` of its parsed form would read in the dump. -/
def MD.render (m : MD) : String := m.renderAux 10000

/-- `_md_val`, then rendered: integers in decimal, globals as `@name`. -/
def MD.rawText : MD → String
  | .val (.int _ v) => toString v
  | .val (.global n _) => "@" ++ n
  | m => m.render

def kindKeys : List (String × ArgKind) :=
  [("air.buffer", .buffer), ("air.indirect_buffer", .buffer), ("air.threadgroup", .threadgroup),
   ("air.texture", .texture), ("air.sampler", .sampler),
   ("air.primitive_acceleration_structure", .raytracing),
   ("air.instance_acceleration_structure", .raytracing),
   ("air.intersection_function_table", .raytracing)]

def builtins : List String :=
  ["air.thread_position_in_grid", "air.thread_position_in_threadgroup",
   "air.threadgroup_position_in_grid", "air.threads_per_grid", "air.threads_per_threadgroup",
   "air.threadgroups_per_grid", "air.thread_index_in_threadgroup",
   "air.thread_index_in_simdgroup", "air.thread_index_in_quadgroup",
   "air.simdgroup_index_in_threadgroup", "air.quadgroup_index_in_threadgroup",
   "air.simdgroups_per_threadgroup", "air.quadgroups_per_threadgroup",
   "air.threads_per_simdgroup", "air.thread_execution_width",
   "air.dispatch_threads_per_threadgroup", "air.dispatch_simdgroups_per_threadgroup",
   "air.dispatch_quadgroups_per_threadgroup", "air.grid_origin", "air.grid_size",
   "air.stage_in_grid_origin", "air.stage_in_grid_size", "air.dispatch_threadgroups_per_grid",
   -- graphics pipeline built-ins & stage inputs (`AIRLean.Sem.Render`)
   "air.vertex_id", "air.instance_id", "air.base_vertex", "air.base_instance", "air.amplification_id",
   "air.vertex_input", "air.fragment_input", "air.position", "air.primitive_id", "air.front_facing",
   "air.point_coord", "air.barycentric_coord", "air.sample_id", "air.sample_mask",
   "air.render_target_array_index", "air.viewport_array_index", "air.color",
   "air.payload", "air.mesh", "air.mesh_grid_properties"]

def mdNat (key : String) : Option MD → Except String Nat
  | some (.val (.int _ v)) =>
    if v < 0 then .error s!"kernel metadata {key}: negative {v}" else .ok v.toNat
  | _ => .error s!"kernel metadata {key}: expected an integer"

/-- `_kernel_arg`: the argument described by one tuple; `none` for a position that is not a
non-negative integer. -/
def kernelArg (items : Array MD) : Except String (Option KernelArg) := do
  let idx : Option Nat := match (items[0]? : Option MD) with
    | some (.val (.int _ v)) => if v ≥ 0 then some v.toNat else none
    | _ => none
  let mut ka : KernelArg := { index := idx.getD 0, kind := .other,
                              raw := items.toList.map MD.rawText }
  let mut j := 1
  let n := items.size
  while j < n do
    let key ← match items[j]! with
      | .str key => pure key
      | _ => j := j + 1; continue
    j := j + 1
    let mut vals : Array MD := #[]
    if ["air.arg_type_name", "air.arg_name", "air.image_format"].contains key then
      if j < n then
        vals := vals.push items[j]!
        j := j + 1
    else
      while j < n && !items[j]!.isStr do
        vals := vals.push items[j]!
        j := j + 1
    if ka.kind == .other then
      if let some k := kindKeys.lookup key then ka := { ka with kind := k }
      else if builtins.contains key then ka := { ka with kind := .builtin, builtin := some key }
    match key with
    | "air.arg_name" => ka := { ka with name := (vals[0]?.map MD.render).getD "" }
    | "air.arg_type_name" => ka := { ka with typeName := (vals[0]?.map MD.render).getD "" }
    | "air.arg_type_size" =>
      if vals.size > 0 then ka := { ka with typeSize := some (← mdNat key vals[0]?) }
    | "air.arg_type_align_size" =>
      if vals.size > 0 then ka := { ka with alignSize := some (← mdNat key vals[0]?) }
    | "air.address_space" =>
      if vals.size > 0 then ka := { ka with addressSpace := some (← mdNat key vals[0]?) }
    | "air.location_index" =>
      if vals.size > 0 then ka := { ka with location := some (← mdNat key vals[0]?) }
    | "air.buffer_size" =>
      if vals.size > 0 then ka := { ka with bufferSize := some (← mdNat key vals[0]?) }
    | "air.read" | "air.read_write" | "air.write" =>
      ka := { ka with access := some (key.drop 4).toString }
    | "air.arg_unused" => ka := { ka with unused := true }
    | _ => pure ()
  if ka.kind == .buffer && ka.addressSpace == some 3 then ka := { ka with kind := .threadgroup }
  pure (idx.map fun i => { ka with index := i })

/-! ## Module -/

/-- An insertion-ordered map with Python dict semantics (a repeated key keeps its first place
and takes the last value). -/
structure OMap (α : Type) where
  items : Array (String × α) := #[]
  index : Std.HashMap String Nat := {}

def OMap.insert {α : Type} (m : OMap α) (k : String) (v : α) : OMap α :=
  let ⟨items, index⟩ := m
  match index.get? k with
  | some j => ⟨items.set! j (k, v), index⟩
  | none =>
    let n := items.size
    ⟨items.push (k, v), index.insert k n⟩

def OMap.get? {α : Type} (m : OMap α) (k : String) : Option α :=
  (m.index.get? k).bind fun j => (m.items[j]?).map (·.2)

def OMap.values {α : Type} (m : OMap α) : List α := m.items.toList.map (·.2)

/-- Line `k` (0-based) of the text: its byte range, without the `\n`. -/
structure Lines where
  b : ByteArray
  starts : Array Nat

def Lines.of (b : ByteArray) : Lines := Id.run do
  let mut starts := #[0]
  for i in [0:b.size] do
    if b.get! i == 10 then starts := starts.push (i + 1)
  pure ⟨b, starts⟩

def Lines.range (L : Lines) (k : Nat) : Nat × Nat :=
  let s := L.starts[k]!
  (s, if k + 1 < L.starts.size then L.starts[k + 1]! - 1 else L.b.size)

def Lines.str (L : Lines) (k : Nat) : String :=
  let (s, e) := L.range k
  Lex.str L.b s e

/-- Does line `k` start with `p`? -/
def Lines.startsWith (L : Lines) (k : Nat) (p : String) : Bool :=
  let (s, e) := L.range k
  let pb := p.toUTF8
  s + pb.size ≤ e && (List.range pb.size).all fun j => L.b.get! (s + j) == pb.get! j

def Lines.isExactly (L : Lines) (k : Nat) (p : String) : Bool :=
  let (s, e) := L.range k
  e - s == p.utf8ByteSize && L.startsWith k p

def runOn {α : Type} (L : Lines) (k : Nat) (types : Std.HashMap String Ty) (p : P α) :
    Except Err α :=
  let (s, e) := L.range k
  match p.run { toks := tokenize L.b s e, i := 0, line := k + 1, types } with
  | .ok a _ => .ok a
  | .error ε _ => .error ε

def runText {α : Type} (text : String) (line : Nat) (types : Std.HashMap String Ty) (p : P α) :
    Except Err α :=
  let b := text.toUTF8
  match p.run { toks := tokenize b 0 b.size, i := 0, line, types } with
  | .ok a _ => .ok a
  | .error ε _ => .error ε

/-- `_parse_md_node`: a tuple, or the raw text of a specialized node. -/
def mdNode (text : String) (line : Nat) (types : Std.HashMap String Ty) : Except Err MD :=
  runText text line types do
    discard (accept "distinct")
    if (← peek) == "!" && (← peekK 1) == "{" then
      skip 2
      pure (.tuple (← mdTupleBody))
    else pure (.str text)

/-- `_LABEL_RE` on a line: the label of `name:` / `"quoted":` at the start of the line. -/
def labelOf (L : Lines) (k : Nat) : Option String :=
  let (s, e) := L.range k
  let b := L.b
  if byteAt b s e == 34 then
    match findQuote b (s + 1) e with
    | some q => if byteAt b (q + 1) e == 58 then some (unesc (str b (s + 1) q)) else none
    | none => none
  else
    let j := skipWhile b isIdent s e
    if j > s && byteAt b j e == 58 then some (str b s j) else none

def isTerminator : Op → Bool
  | .br .. | .condbr .. | .switch .. | .ret .. | .unreachable => true
  | _ => false

/-- Is the line blank or a comment after stripping? -/
def blankOrComment (L : Lines) (k : Nat) : Bool :=
  let (s, e) := L.range k
  let j := skipWhile L.b isSpace s e
  j ≥ e || L.b.get! j == 59

/-- Body lines `[first, stop)` of a function (`_parse_body`). -/
def body (L : Lines) (types : Std.HashMap String Ty) (first stop num : Nat) :
    Except Err (Array Block) := do
  let mut blocks : Array Block := #[]
  let mut cur : Option Block := none
  let mut k := first
  while k < stop do
    if blankOrComment L k then k := k + 1; continue
    let (s, e) := L.range k
    let c := L.b.get! s
    if c != 32 && c != 9 then
      let some l := labelOf L k
        | throw ⟨k + 1, s!"unexpected line in function body: {((L.str k).trimAscii.toString.take 80).toString}"⟩
      if let some b := cur then blocks := blocks.push b
      cur := some { label := l, instrs := #[] }
      k := k + 1
      continue
    let toks := tokenize L.b s e
    let line := k + 1
    let mut toks := toks
    k := k + 1
    if toks[0]? == some "switch" && !toks.contains "]" then
      -- a multi-line switch: up to the line holding the closing `]`
      let mut done := false
      while k < stop && !done do
        let (s2, e2) := L.range k
        let more := tokenize L.b s2 e2
        toks := toks ++ more
        k := k + 1
        if more.contains "]" then done := true
      if !done then throw ⟨line, "unterminated switch"⟩
    let ins ← match instrLine.run { toks, i := 0, line, types } with
      | .ok a _ => pure a
      | .error ε _ => throw ε
    let b := cur.getD { label := toString num, instrs := #[] }
    cur := some { b with instrs := b.instrs.push ins }
  if let some b := cur then blocks := blocks.push b
  for b in blocks do
    match b.instrs.back? with
    | some i =>
      if !isTerminator i.op then
        throw ⟨i.line, s!"block %{b.label} does not end in a supported terminator"⟩
    | none => throw ⟨first + 1, s!"block %{b.label} does not end in a supported terminator"⟩
  pure blocks

/-- `!name = ...` / `!N = ...`: the key (without `!`) and the text after ` = `. -/
def mdLine (L : Lines) (k : Nat) : Option (String × String) :=
  let (s, e) := L.range k
  let b := L.b
  let j := skipWhile b isIdent (s + 1) e
  if j > s + 1 && byteAt b j e == 32 && byteAt b (j + 1) e == 61 && byteAt b (j + 2) e == 32 then
    some (str b (s + 1) j, str b (j + 3) e)
  else none

/-- `attributes #N = { ... }`: `#N` and the stripped text between the braces. -/
def attrLine (L : Lines) (k : Nat) : Option (String × String) := do
  let (s, e) := L.range k
  let b := L.b
  let h := s + "attributes #".length
  let j := skipWhile b isDigit h e
  if j == h then none
  if !(byteAt b j e == 32 && byteAt b (j + 1) e == 61 && byteAt b (j + 2) e == 32
       && byteAt b (j + 3) e == 123) then none
  -- the last `}` followed only by spaces
  let mut t := e
  while t > j + 4 && isSpace (b.get! (t - 1)) do t := t - 1
  if t ≤ j + 4 || b.get! (t - 1) != 125 then none
  pure (str b (s + "attributes ".length) j, (str b (j + 4) (t - 1)).trimAscii.toString)

/-- `"..."` in a `target` line: from the first to the last quote. -/
def quoted (L : Lines) (k : Nat) : Option String := do
  let (s, e) := L.range k
  let b := L.b
  let q1 ← findQuote b s e
  let mut q2 := e
  while q2 > q1 + 1 && b.get! (q2 - 1) != 34 do q2 := q2 - 1
  if q2 ≤ q1 + 1 then none
  pure (str b (q1 + 1) (q2 - 1))

/-- A function's lines (`Kernel.parseKernel` parses only the functions it needs): its
`define`/`declare` line and, for a definition, its body lines `[start, stop)` (`stop` is the line
of the closing `}`). -/
structure FnLines where
  header : Nat
  start : Nat
  stop : Nat
  isDef : Bool
  deriving Inhabited

/-- The name a `define`/`declare` line gives its function: its first `@` token (`_NAME_RE`). -/
def fnName (L : Lines) (k : Nat) : Option String :=
  let (s, e) := L.range k
  ((tokenize L.b s e).find? (tb · 0 == 64)).map nameOf

/-- One function parsed from its lines, as `parseModule` parses it. -/
def parseFn (L : Lines) (types : Std.HashMap String Ty) (fl : FnLines) : Except Err Function := do
  let (f, num) ← runOn L fl.header types fnHeader
  if !fl.isDef then return f
  let blocks ← body L types fl.start fl.stop num
  if blocks.isEmpty then throw ⟨fl.start, "function definition without a body"⟩
  pure { f with blocks }

/-- What the top-level pass over a module collects besides its functions. -/
structure Top where
  L : Lines
  tys : OMap (Option Ty)
  types : Std.HashMap String Ty
  globals : OMap GlobalVar
  metadata : OMap String
  attrGroups : OMap String
  /-- Numbered metadata: its text and line. -/
  mdRaw : Std.HashMap Nat (String × Nat)
  /-- Named metadata: its node references. -/
  namedMd : Std.HashMap String (Array Nat)
  triple : String
  datalayout : String

/-- The top-level pass over a module: every line but function bodies, which are parsed with
their function (`fns`) or, when `lazy`, only located (`lines`). -/
def scan (b : ByteArray) (lazy : Bool) : Except Err (Top × OMap Function × OMap FnLines) := do
  if (String.fromUTF8? b).isNone then throw ⟨0, "the file is not valid UTF-8"⟩
  let L := Lines.of b
  let n := L.starts.size
  -- separate variables, not a structure: each collection is updated in place
  let mut tys : OMap (Option Ty) := {}
  let mut globals : OMap GlobalVar := {}
  let mut fns : OMap Function := {}
  let mut lines : OMap FnLines := {}
  let mut metadata : OMap String := {}
  let mut attrGroups : OMap String := {}
  let mut mdRaw : Std.HashMap Nat (String × Nat) := {}      -- numbered: text and line
  let mut namedMd : Std.HashMap String (Array Nat) := {}    -- named: its node references
  let mut triple := ""
  let mut datalayout := ""
  -- pass 1: named types
  for k in [0:n] do
    if L.startsWith k "%" then
      let (nm, t) ← runOn L k {} typeDef
      tys := tys.insert nm t
  let types : Std.HashMap String Ty := tys.items.foldl
    (fun m (nm, t) => m.insert nm (t.getD (.struct [] false))) {}
  let mut k := 0
  for _ in [0:n] do
    if k ≥ n then break
    let line := k
    k := k + 1
    let (s, e) := L.range line
    if s ≥ e then continue
    let c := b.get! s
    if c == 59 || c == 37 then continue
    if c == 64 then
      let g ← runOn L line types globalDef
      globals := globals.insert g.name g
    else if lazy && (L.startsWith line "define " || L.startsWith line "declare ") then
      let some nm := fnName L line | throw ⟨line + 1, "expected function name"⟩
      if L.startsWith line "define " then
        let start := k
        while k < n && !L.isExactly k "}" do k := k + 1
        if k ≥ n then throw ⟨start, "unterminated function body"⟩
        lines := lines.insert nm ⟨line, start, k, true⟩
        k := k + 1
      else lines := lines.insert nm ⟨line, k, k, false⟩
    else if L.startsWith line "define " || L.startsWith line "declare " then
      let (f, num) ← runOn L line types fnHeader
      let mut f := f
      if L.startsWith line "define " then
        let start := k
        while k < n && !L.isExactly k "}" do k := k + 1
        if k ≥ n then throw ⟨start, "unterminated function body"⟩
        let blocks ← body L types start k num
        if blocks.isEmpty then throw ⟨start, "function definition without a body"⟩
        f := { f with blocks }
        k := k + 1
      fns := fns.insert f.name f
    else if c == 33 then
      let some (key, rhs) := mdLine L line
        | throw ⟨line + 1, s!"unrecognised metadata line: {((L.str line).take 80).toString}"⟩
      metadata := metadata.insert ("!" ++ key) rhs
      if digitsFrom key 0 then
        mdRaw := mdRaw.insert key.toNat! (rhs, line + 1)
      else
        let node ← mdNode rhs (line + 1) types
        let refs := match node with
          | .tuple xs => xs.filterMap fun | .ref r => some r | _ => none
          | _ => #[]
        namedMd := namedMd.insert key refs
    else if L.startsWith line "attributes #" then
      let some (key, txt) := attrLine L line | throw ⟨line + 1, "malformed attribute group"⟩
      attrGroups := attrGroups.insert key txt
    else if L.startsWith line "target datalayout" || L.startsWith line "target triple" then
      let some v := quoted L line
        | throw ⟨line + 1, s!"unrecognised target line: {((L.str line).take 80).toString}"⟩
      if L.startsWith line "target datalayout" then datalayout := v
      else triple := v
    else if L.startsWith line "source_filename" || c == 36 then continue
    else if L.startsWith line "module asm" then
      throw ⟨line + 1, "module-level inline asm is not supported"⟩
    else throw ⟨line + 1, s!"unrecognised top-level line: {((L.str line).take 80).toString}"⟩
  pure (⟨L, tys, types, globals, metadata, attrGroups, mdRaw, namedMd, triple, datalayout⟩, fns,
    lines)

/-- Global function names referenced by an `llvm.global_ctors` entry, unwrapping only
pointer-preserving casts/GEPs and collecting both arms of `select`. -/
private def ctorGlobals : Value → List String
  | .global nm _ => [nm]
  | .cexpr _ e =>
    match e with
    | .gep _ _ v _ => ctorGlobals v
    | .cast op v => if op == "bitcast" || op == "addrspacecast" then ctorGlobals v else []
    | .select _ a b => ctorGlobals a ++ ctorGlobals b
    | _ => []
  | _ => []

/-- The module of `t` and the functions `fns`, with the kernels the `!air.kernel` nodes
`kernelRefs` describe: module metadata (`_fill_module_md`), kernels (`_kernel_info`) and static
initialisers. -/
def assemble (t : Top) (fns : OMap Function) (kernelRefs : Array Nat) : Except Err Module := do
  let ⟨_, tys, types, globals, metadata, attrGroups, mdRaw, namedMd, triple, datalayout⟩ := t
  let get (r : Nat) : Except Err MD := do
    let some (txt, l) := mdRaw.get? r | throw ⟨0, s!"reference to undefined metadata !{r}"⟩
    mdNode txt l types
  let named (key : String) : Array Nat := (namedMd.get? key).getD #[]
  let liftE {α : Type} (x : Except String α) : Except Err α :=
    match x with | .ok a => .ok a | .error m => .error ⟨0, m⟩
  -- module metadata (`_fill_module_md`)
  let mut opts := #[]
  for r in named "air.compile_options" do
    match ((← get r).items[0]? : Option MD) with
    | some (.str o) => opts := opts.push o
    | _ => pure ()
  for r in (named "air.version").extract 0 1 do discard (get r)
  for r in (named "air.language_version").extract 0 1 do discard (get r)
  let mut fcs := #[]
  for r in named "air.function_constants" do
    let items := (← get r).items
    if items.isEmpty then continue
    fcs := fcs.push {
      global := match items[0]! with | .val (.global g _) => some g | _ => none
      type := items[1]?.map MD.render
      name := items[2]?.map MD.render
      index := ← match (items[3]? : Option MD) with
        | some (.val (.int _ v)) =>
          if v < 0 then throw ⟨0, s!"negative function constant index {v}"⟩ else pure (some v.toNat)
        | _ => pure none : FunctionConstant }
  -- kernels (`_kernel_info`)
  let mut kernels : OMap KernelInfo := {}
  for r in kernelRefs do
    let node := (← get r).items
    let some (.val (.global kname _)) := (node[0]? : Option MD) | continue
    let fn := fns.get? kname
    let mut args := #[]
    if let some (.ref ar) := (node[2]? : Option MD) then
      for a in (← get ar).items do
        let a ← match a with
          | .ref x => get x
          | a => pure a
        if let .tuple xs := a then
          if xs.isEmpty then continue
          match ← liftE (kernelArg xs) with
          | some ka => args := args.push ka
          | none =>
            throw ⟨0, s!"kernel {kname}: argument without a position"⟩
    let mut mwg := none
    for x in node.extract 3 node.size do
      let x ← match x with
        | .ref y => get y
        | x => pure x
      if let .tuple xs := x then
        if let some (.str "air.max_work_group_size") := (xs[0]? : Option MD) then
          mwg := some (← liftE (mdNat "air.max_work_group_size" xs[1]?))
    if let some f := fn then
      let byIdx : Std.HashMap Nat KernelArg := args.foldl (fun m a => m.insert a.index a) {}
      args := (List.range f.params.length).toArray.map fun i =>
        (byIdx.get? i).getD { index := i, kind := .other }
    kernels := kernels.insert kname { name := kname, args := args.toList, maxWorkGroupSize := mwg }
  -- static initialisers
  let functions := fns.values
  let mut inits := (functions.filter (·.sect == some "air.static_init")).map (·.name) |>.toArray
  if let some g := globals.get? "llvm.global_ctors" then
    if let some (.agg _ es) := g.init then
      for e in es do
        if let .agg _ (_ :: fn :: _) := e then
          for nm in ctorGlobals fn do
            if !inits.contains nm then inits := inits.push nm
  pure {
    triple, datalayout
    types := tys.items.toList.filterMap fun (nm, t) => t.map (nm, ·)
    opaqueTypes := tys.items.toList.filterMap fun (nm, t) => if t.isNone then some nm else none
    globals := globals.values, functions, kernels := kernels.values
    compileOptions := opts.toList, staticInits := inits.toList
    functionConstants := fcs.toList, attrGroups := attrGroups.items.toList
    metadata := metadata.items }

/-- All entry-point metadata node references: compute (`!air.kernel`) plus graphics stages
(`!air.vertex`, `!air.fragment`, `!air.mesh`, `!air.object`). -/
def entryRefs (t : Top) : Array Nat :=
  ["air.kernel", "air.vertex", "air.fragment", "air.mesh", "air.object"].foldl
    (fun acc k => acc ++ (t.namedMd.get? k).getD #[]) #[]

/-- Parse a whole module (`parse_module`). -/
def parseModule (b : ByteArray) : Except Err Module := do
  let (t, fns, _) ← scan b false
  assemble t fns (entryRefs t)

end AIRLean.IR.Parse
