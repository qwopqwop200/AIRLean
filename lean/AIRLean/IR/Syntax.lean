/-!
# AIR syntax

The abstract syntax of the LLVM 14 typed-pointer subset that Apple's AIR uses: the shared
contract between the Lean parser (`AIRLean.IR.Parse`), the evaluator (`AIRLean.Sem.*`) and the
checkers (`AIRLean.Check.*`). It mirrors `tests/air_ref/ast.py`, which is the inventory of what
AIR uses, but with one constructor per instruction instead of an opcode string.

Conventions (as in `tests/air_ref/ast.py`):
* local names without `%`, global names without `@`; numbered values keep their number as a
  string; block labels without `%`;
* every instruction keeps its 1-based `.ll` line (`line`) for reporting;
* anything outside the subset is a parse error (`Unsupported`), never skipped. Unknown
  attributes and metadata attachments may be ignored; attachments are kept as raw text.
-/

namespace AIRLean.IR

/-- Floating-point formats AIR uses. -/
inductive FKind where
  | half | bfloat | float | double
  deriving Repr, BEq, DecidableEq, Inhabited, Hashable

def FKind.bits : FKind → Nat
  | .half => 16 | .bfloat => 16 | .float => 32 | .double => 64

/-- Address spaces: 0 thread (private), 1 device, 2 constant, 3 threadgroup; others are kept
as numbers (8 is used for closures). -/
abbrev AddrSpace := Nat

inductive Ty where
  | int (bits : Nat)
  | float (k : FKind)
  | void
  | label
  | metadata
  | ptr (pointee : Ty) (as : AddrSpace)
  | vec (n : Nat) (elem : Ty)
  | arr (n : Nat) (elem : Ty)
  /-- A literal struct; `packed` for `<{ ... }>`. -/
  | struct (fields : List Ty) (packed : Bool)
  /-- A reference to a named struct type, resolved through `Module.types` (named types can be
  recursive). -/
  | named (name : String)
  | func (ret : Ty) (params : List Ty) (vararg : Bool)
  deriving Repr, BEq, Inhabited

/-- Integer and float flags of an instruction: `nsw nuw exact inbounds volatile` and the
fast-math flags `nnan ninf nsz arcp contract afn reassoc fast`. -/
abbrev Flags := List String

inductive BinOp where
  | add | sub | mul | sdiv | udiv | srem | urem | shl | lshr | ashr | and | or | xor
  | fadd | fsub | fmul | fdiv | frem
  deriving Repr, BEq, DecidableEq, Inhabited

inductive ICmp where
  | eq | ne | ugt | uge | ult | ule | sgt | sge | slt | sle
  deriving Repr, BEq, DecidableEq, Inhabited

inductive FCmp where
  | false | oeq | ogt | oge | olt | ole | one | ord
  | ueq | ugt | uge | ult | ule | une | uno | true
  deriving Repr, BEq, DecidableEq, Inhabited

mutual
inductive Value where
  | local (name : String) (ty : Ty)
  | global (name : String) (ty : Ty)
  /-- As written; `i1` true is 1. May be negative (two's complement of `ty`'s width). -/
  | int (ty : Ty) (value : Int)
  /-- The exact IEEE bit pattern in `ty`'s format. -/
  | float (ty : Ty) (bits : Nat)
  | null (ty : Ty)
  | undef (ty : Ty)
  | poison (ty : Ty)
  | zero (ty : Ty)
  /-- Constant vector, array, struct or `c"..."` string. -/
  | agg (ty : Ty) (elems : List Value)
  /-- A constant expression (`getelementptr`, `bitcast`, `addrspacecast`, ...): the same shape
  as the instruction it names. -/
  | cexpr (ty : Ty) (e : ConstExpr)
  /-- A metadata operand of a call, raw text. -/
  | md (text : String)
  deriving Repr, Inhabited

inductive ConstExpr where
  | gep (srcTy : Ty) (inbounds : Bool) (base : Value) (idx : List Value)
  | cast (op : String) (v : Value)
  /-- `add nsw (...)` and the other binary operators; flags as in `Instr.flags`. -/
  | bin (op : BinOp) (flags : Flags) (a b : Value)
  | icmp (p : ICmp) (a b : Value)
  | fcmp (p : FCmp) (a b : Value)
  | select (c a b : Value)
  deriving Repr, Inhabited
end

inductive CastOp where
  | zext | sext | trunc | fpext | fptrunc | bitcast | addrspacecast
  | fptosi | fptoui | sitofp | uitofp | ptrtoint | inttoptr
  deriving Repr, BEq, DecidableEq, Inhabited

inductive RmwOp where
  | xchg | add | sub | and | nand | or | xor | max | min | umax | umin | fadd | fsub
  | fmax | fmin
  deriving Repr, BEq, DecidableEq, Inhabited

inductive Ordering where
  | notatomic | unordered | monotonic | acquire | release | acq_rel | seq_cst
  deriving Repr, BEq, DecidableEq, Inhabited

/-- One instruction. `res` is the result local (none for `store`, branches, void calls). -/
inductive Op where
  | bin (op : BinOp) (a b : Value)
  | fneg (a : Value)
  | freeze (a : Value)
  | icmp (p : ICmp) (a b : Value)
  | fcmp (p : FCmp) (a b : Value)
  | select (c t f : Value)
  | cast (op : CastOp) (v : Value) (dst : Ty)
  | phi (incoming : List (Value × String))
  | gep (srcTy : Ty) (base : Value) (idx : List Value)
  | load (ty : Ty) (ptr : Value) (align : Option Nat)
  | store (v ptr : Value) (align : Option Nat)
  | alloca (allocTy : Ty) (count : Option Value) (align : Option Nat)
  /-- A direct call; `attrs` the call-site function attributes, raw (attribute groups as
  `#N`). A call through a cast of a function names that function; `fnTy` is the type at the call
  site. `tail`, return and argument attributes are not kept. -/
  | call (callee : String) (fnTy : Ty) (args : List Value) (attrs : List String)
  | br (target : String)
  | condbr (c : Value) (t f : String)
  | switch (c : Value) (dflt : String) (cases : List (Int × String))
  | ret (v : Option Value)
  | unreachable
  | extractelement (v idx : Value)
  | insertelement (v elt idx : Value)
  /-- `mask` lanes are `none` for an undef or poison lane. -/
  | shufflevector (a b : Value) (mask : List (Option Nat))
  | extractvalue (agg : Value) (idx : List Nat)
  | insertvalue (agg elt : Value) (idx : List Nat)
  | atomicrmw (op : RmwOp) (ptr v : Value) (ord : Ordering)
  | cmpxchg (ptr cmp new : Value) (succ fail : Ordering) (weak : Bool)
  | fence (ord : Ordering)
  deriving Repr, Inhabited

structure Instr where
  res : Option String
  /-- The result type; `void` when there is no result. -/
  ty : Ty
  op : Op
  flags : Flags := []
  /-- Attached metadata, name to raw text (`!dbg` and others). -/
  md : List (String × String) := []
  line : Nat
  deriving Repr, Inhabited

structure Block where
  label : String
  /-- The last one is the terminator. -/
  instrs : Array Instr
  deriving Repr, Inhabited

structure Param where
  ty : Ty
  name : String
  attrs : List String := []
  deriving Repr, Inhabited

structure Function where
  name : String
  ret : Ty
  params : List Param
  /-- Empty for a declaration. -/
  blocks : Array Block
  attrs : List String := []
  sect : Option String := none
  line : Nat := 0
  deriving Repr, Inhabited

def Function.isDecl (f : Function) : Bool := f.blocks.isEmpty

structure GlobalVar where
  name : String
  /-- The value type, not the pointer type. -/
  ty : Ty
  as : AddrSpace
  init : Option Value
  isConst : Bool
  linkage : String := ""
  align : Option Nat := none
  line : Nat := 0
  sect : Option String := none
  externallyInitialized : Bool := false
  deriving Repr, Inhabited

/-- How a kernel parameter is bound (from `!air.kernel` metadata). -/
inductive ArgKind where
  | buffer | builtin | threadgroup | texture | sampler | raytracing | other
  deriving Repr, BEq, DecidableEq, Inhabited

structure KernelArg where
  index : Nat
  kind : ArgKind
  name : String := ""
  typeName : String := ""
  typeSize : Option Nat := none
  alignSize : Option Nat := none
  addressSpace : Option Nat := none
  /-- The `[[buffer(n)]]` / `[[threadgroup(n)]]` slot. -/
  location : Option Nat := none
  /-- `read`, `read_write` or `write`. -/
  access : Option String := none
  bufferSize : Option Nat := none
  /-- e.g. `air.thread_position_in_grid`. -/
  builtin : Option String := none
  unused : Bool := false
  /-- Every item of the argument's metadata tuple as text: integers in decimal, globals as
  `@name`, node references as `!N`, strings as they are (`ka.raw` in Python, where
  `air.function_constant` guards are read). -/
  raw : List String := []
  deriving Repr, Inhabited

structure KernelInfo where
  name : String
  args : List KernelArg
  maxWorkGroupSize : Option Nat := none
  deriving Repr, Inhabited

/-- An entry of `!air.function_constants`: the global holding the value, its type and name
(metadata items as text) and its index. -/
structure FunctionConstant where
  global : Option String
  type : Option String
  name : Option String
  index : Option Nat
  deriving Repr, Inhabited

structure Module where
  triple : String := ""
  datalayout : String := ""
  /-- Named struct types, fields resolved. -/
  types : List (String × Ty) := []
  globals : List GlobalVar := []
  functions : List Function := []
  kernels : List KernelInfo := []
  /-- e.g. `air.compile.fast_math_disable`. -/
  compileOptions : List String := []
  /-- Functions in section `air.static_init`. -/
  staticInits : List String := []
  /-- Named struct types declared `opaque` (not in `types`; `resolve` keeps them `named`). -/
  opaqueTypes : List String := []
  functionConstants : List FunctionConstant := []
  /-- `#N` to the raw text inside `attributes #N = { ... }`. -/
  attrGroups : List (String × String) := []
  /-- Every metadata line, `!N` or `!name` to the raw text after ` = `. -/
  metadata : Array (String × String) := #[]
  deriving Repr, Inhabited

def Module.resolve (m : Module) : Ty → Ty
  | .named n => (m.types.lookup n).getD (.named n)
  | t => t

def Module.function? (m : Module) (n : String) : Option Function :=
  m.functions.find? (·.name == n)

/-! ## Keywords of the text -/

def binop? : String → Option BinOp
  | "add" => some .add | "sub" => some .sub | "mul" => some .mul | "sdiv" => some .sdiv
  | "udiv" => some .udiv | "srem" => some .srem | "urem" => some .urem | "shl" => some .shl
  | "lshr" => some .lshr | "ashr" => some .ashr | "and" => some .and | "or" => some .or
  | "xor" => some .xor | "fadd" => some .fadd | "fsub" => some .fsub | "fmul" => some .fmul
  | "fdiv" => some .fdiv | "frem" => some .frem | _ => none

def castop? : String → Option CastOp
  | "zext" => some .zext | "sext" => some .sext | "trunc" => some .trunc
  | "fpext" => some .fpext | "fptrunc" => some .fptrunc | "bitcast" => some .bitcast
  | "addrspacecast" => some .addrspacecast | "fptosi" => some .fptosi
  | "fptoui" => some .fptoui | "sitofp" => some .sitofp | "uitofp" => some .uitofp
  | "ptrtoint" => some .ptrtoint | "inttoptr" => some .inttoptr | _ => none

def icmp? : String → Option ICmp
  | "eq" => some .eq | "ne" => some .ne | "ugt" => some .ugt | "uge" => some .uge
  | "ult" => some .ult | "ule" => some .ule | "sgt" => some .sgt | "sge" => some .sge
  | "slt" => some .slt | "sle" => some .sle | _ => none

def fcmp? : String → Option FCmp
  | "false" => some .false | "oeq" => some .oeq | "ogt" => some .ogt | "oge" => some .oge
  | "olt" => some .olt | "ole" => some .ole | "one" => some .one | "ord" => some .ord
  | "ueq" => some .ueq | "ugt" => some .ugt | "uge" => some .uge | "ult" => some .ult
  | "ule" => some .ule | "une" => some .une | "uno" => some .uno | "true" => some .true
  | _ => none

def fkind? : String → Option FKind
  | "half" => some .half | "bfloat" => some .bfloat | "float" => some .float
  | "double" => some .double | _ => none

end AIRLean.IR
