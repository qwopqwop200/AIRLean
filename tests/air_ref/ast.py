"""AST for the subset of LLVM IR (LLVM 14 typed-pointer dialect) that Apple's AIR uses.

The former `airlean.air.ast`: the shared contract between the reference parser
(tests/air_ref/parse.py, the Python parser Lean's is tested against) and the test references
that read a parsed module (tests/sem_ref and the others); no production path parses AIR in
Python (Lean does, lean/AIRLean/IR/). It is
deliberately small and generic: one `Instr` class with an opcode string and op-specific `extra`
fields, rather than a class per opcode.

Conventions
-----------
* Local value names are stored WITHOUT the leading '%', global names WITHOUT '@'.
  Numbered values keep their number as a string ("12").
* Block labels are stored without '%' ("12", "entry").
* Every parsed object keeps `line` (1-based line number in the .ll text) for reporting.
* Anything the parser does not understand must raise `Unsupported`, never be skipped
  silently. Unknown *attributes* and metadata attachments may be ignored.
"""
from __future__ import annotations

from dataclasses import dataclass, field
from typing import Optional, Union


# The callee of an indirect call (lean/AIRLean/IR/Parse.lean `indirectCallee`): no evaluator
# models it, so a run that reaches one stops ("cannot check"); the calls through recorded
# visible function tables are made direct before (lean/AIRLean/IR/Devirt.lean).
INDIRECT_CALLEE = "airlean.indirect_call"


from airlean.errors import Unsupported  # noqa: E402,F401  (one class: production raises it too)


# --------------------------------------------------------------------------- types

@dataclass(frozen=True)
class IntType:
    bits: int                      # i1, i5, i8, i16, i32, i64 ...

    def __str__(self) -> str:
        return f"i{self.bits}"


@dataclass(frozen=True)
class FloatType:
    kind: str                      # 'half' | 'bfloat' | 'float' | 'double'

    @property
    def bits(self) -> int:
        return {"half": 16, "bfloat": 16, "float": 32, "double": 64}[self.kind]

    def __str__(self) -> str:
        return self.kind


@dataclass(frozen=True)
class VoidType:
    def __str__(self) -> str:
        return "void"


@dataclass(frozen=True)
class LabelType:
    def __str__(self) -> str:
        return "label"


@dataclass(frozen=True)
class MetadataType:
    def __str__(self) -> str:
        return "metadata"


@dataclass(frozen=True)
class PtrType:
    pointee: "Type"                # typed pointers (LLVM 14). `i8*` etc.
    addrspace: int = 0             # 0 thread, 1 device, 2 constant, 3 threadgroup, 8 (closures)

    def __str__(self) -> str:
        a = f" addrspace({self.addrspace})" if self.addrspace else ""
        return f"{self.pointee}{a}*"


@dataclass(frozen=True)
class VecType:
    n: int
    elem: "Type"

    def __str__(self) -> str:
        return f"<{self.n} x {self.elem}>"


@dataclass(frozen=True)
class ArrType:
    n: int
    elem: "Type"

    def __str__(self) -> str:
        return f"[{self.n} x {self.elem}]"


@dataclass(frozen=True)
class StructType:
    fields: tuple                  # tuple[Type, ...]; empty for opaque
    packed: bool = False
    name: Optional[str] = None     # set for named types (%struct.foo); fields resolved
    opaque: bool = False

    def __str__(self) -> str:
        if self.name is not None:
            return f"%{self.name}"
        inner = ", ".join(str(f) for f in self.fields)
        return f"<{{ {inner} }}>" if self.packed else f"{{ {inner} }}"


@dataclass(frozen=True)
class NamedTypeRef:
    """Reference to a named struct type, resolved lazily through Module.types.
    Needed because named types can be recursive. Use Module.resolve(t)."""
    name: str

    def __str__(self) -> str:
        return f"%{self.name}"


@dataclass(frozen=True)
class FuncType:
    ret: "Type"
    params: tuple                  # tuple[Type, ...]
    vararg: bool = False

    def __str__(self) -> str:
        return f"{self.ret} ({', '.join(map(str, self.params))})"


Type = Union[IntType, FloatType, VoidType, LabelType, MetadataType, PtrType, VecType,
             ArrType, StructType, NamedTypeRef, FuncType]


# --------------------------------------------------------------------------- values

@dataclass(frozen=True)
class Local:
    name: str
    ty: Type


@dataclass(frozen=True)
class GlobalRef:
    name: str
    ty: Type                       # pointer type of the global (or function pointer)


@dataclass(frozen=True)
class ConstInt:
    ty: IntType
    value: int                     # as written; i1 true=1 false=0. May be negative.


@dataclass(frozen=True)
class ConstFloat:
    ty: FloatType
    bits: int                      # exact IEEE bit pattern in ty's format
    # (parser converts decimal / 0x hex / 0xH 0xR 0xK forms to the bit pattern)


@dataclass(frozen=True)
class ConstNull:
    ty: Type                       # pointer type


@dataclass(frozen=True)
class Undef:
    ty: Type


@dataclass(frozen=True)
class Poison:
    ty: Type


@dataclass(frozen=True)
class ZeroInit:
    ty: Type                       # zeroinitializer of an aggregate/vector


@dataclass(frozen=True)
class ConstAgg:
    """Constant vector / array / struct: <...>, [...], {...}, c"..." strings."""
    ty: Type
    elems: tuple                   # tuple[Value, ...]


@dataclass(frozen=True)
class ConstExpr:
    """Constant expression, e.g. getelementptr inbounds (...), bitcast (... to ...),
    addrspacecast (...). Uses the same opcode / extra conventions as Instr."""
    op: str
    ty: Type                       # result type
    args: tuple                    # tuple[Value, ...]
    flags: frozenset = frozenset()
    extra: tuple = ()              # tuple of (key, value) pairs (hashable), e.g. (("src_ty", T),)


@dataclass(frozen=True)
class MetadataValue:
    """Metadata operand of a call (e.g. !"round.dynamic"). Raw text."""
    text: str


Value = Union[Local, GlobalRef, ConstInt, ConstFloat, ConstNull, Undef, Poison, ZeroInit,
              ConstAgg, ConstExpr, MetadataValue]


# --------------------------------------------------------------------------- instructions

# Opcode strings used in Instr.op (exactly LLVM's names, plus 'condbr'):
BINOPS = {"add", "sub", "mul", "sdiv", "udiv", "srem", "urem", "shl", "lshr", "ashr",
          "and", "or", "xor", "fadd", "fsub", "fmul", "fdiv", "frem"}
CASTS = {"zext", "sext", "trunc", "fpext", "fptrunc", "bitcast", "addrspacecast",
         "fptosi", "fptoui", "sitofp", "uitofp", "ptrtoint", "inttoptr"}
OTHER = {"fneg", "icmp", "fcmp", "select", "phi", "getelementptr", "load", "store", "alloca",
         "call", "br", "condbr", "switch", "ret", "unreachable", "extractelement",
         "insertelement", "shufflevector", "extractvalue", "insertvalue", "freeze",
         "atomicrmw", "cmpxchg", "fence"}


@dataclass
class Instr:
    op: str                        # see sets above
    res: Optional[str]             # result local name (no '%'), None if no result
    ty: Optional[Type]             # result type (None for store/br/void call...)
    args: list                     # operand Values, in LLVM textual order (see per-op notes)
    flags: frozenset = frozenset() # nsw nuw exact inbounds volatile; fast-math flags:
                                   # nnan ninf nsz arcp contract afn reassoc fast
    pred: Optional[str] = None     # icmp/fcmp predicate: eq ne slt ... / oeq one ... true false
    extra: dict = field(default_factory=dict)
    line: int = 0

    # Per-op layout of args / extra:
    #  binop/fneg/freeze : args = operands
    #  icmp/fcmp         : args = [a, b], pred set
    #  select            : args = [cond, t, f]
    #  cast              : args = [v]; ty = destination type
    #  phi               : args = []; extra['incoming'] = [(Value, label), ...]
    #  getelementptr     : args = [base_ptr, idx0, idx1, ...]; extra['src_ty'] = source elem type
    #  load              : args = [ptr]; extra['align'] (int|None)
    #  store             : args = [value, ptr]; extra['align']
    #  alloca            : args = [count] or []; extra['alloc_ty'], extra['align']
    #  call              : args = call arguments; extra['callee'] = function name (no '@')
    #                      extra['fn_ty'] = FuncType; an indirect call `call T %f(...)` has
    #                      callee INDIRECT_CALLEE and %f first in args
    #  br                : args = []; extra['target'] = label
    #  condbr            : args = [cond]; extra['true'], extra['false'] = labels
    #  switch            : args = [cond]; extra['default'] = label; extra['cases'] = [(int, label)]
    #  ret               : args = [] or [v]
    #  extractelement    : args = [vec, idx]
    #  insertelement     : args = [vec, elt, idx]
    #  shufflevector     : args = [v1, v2]; extra['mask'] = list[int] (-1 for undef/poison lane)
    #  extractvalue      : args = [agg]; extra['indices'] = list[int]
    #  insertvalue       : args = [agg, elt]; extra['indices'] = list[int]
    #  atomicrmw         : args = [ptr, val]; extra['op'], extra['ordering']
    #  cmpxchg           : args = [ptr, cmp, new]; extra['ordering'] ...
    #  Any instruction  : extra['md'] = dict of attached metadata names -> raw text (optional)


@dataclass
class Block:
    label: str
    instrs: list                   # list[Instr]; last one is the terminator


@dataclass
class Param:
    ty: Type
    name: str                      # local name without '%'
    attrs: tuple = ()              # raw attribute strings, e.g. ('noundef', '"air-buffer-no-alias"')


@dataclass
class Function:
    name: str                      # without '@'
    ret: Type
    params: list                   # list[Param]
    blocks: list                   # list[Block]; empty for declarations
    is_decl: bool = False
    attrs: tuple = ()
    section: Optional[str] = None
    line: int = 0


@dataclass
class GlobalVar:
    name: str                      # without '@'
    ty: Type                       # value type (NOT pointer type)
    addrspace: int
    init: Optional[Value]          # None for external declarations
    is_const: bool
    linkage: str = ""              # internal, external, ...
    externally_initialized: bool = False
    section: Optional[str] = None
    align: Optional[int] = None
    line: int = 0


# --------------------------------------------------------------------------- kernel metadata

@dataclass
class KernelArg:
    index: int                     # position in the function's parameter list
    kind: str                      # 'buffer' | 'builtin' | 'threadgroup' | 'texture' | 'sampler'
                                   # | 'other'
    name: str = ""                 # air.arg_name
    type_name: str = ""            # air.arg_type_name (MSL spelling: float, uint, half ...)
    type_size: Optional[int] = None        # air.arg_type_size
    align_size: Optional[int] = None       # air.arg_type_align_size
    address_space: Optional[int] = None    # air.address_space
    location_index: Optional[int] = None   # [[buffer(n)]] / [[threadgroup(n)]] slot
    access: Optional[str] = None           # 'read' | 'read_write' | 'write'
    buffer_size: Optional[int] = None      # air.buffer_size (fixed-size constant refs)
    builtin: Optional[str] = None          # e.g. 'air.thread_position_in_grid'
    unused: bool = False                   # air.arg_unused
    raw: tuple = ()                        # raw metadata items for anything not modelled


@dataclass
class KernelInfo:
    name: str
    args: list                     # list[KernelArg], one per parameter, same order
    max_work_group_size: Optional[int] = None


# --------------------------------------------------------------------------- module

@dataclass
class Module:
    source_path: str = ""
    triple: str = ""
    datalayout: str = ""
    types: dict = field(default_factory=dict)          # name -> StructType (fields resolved)
    globals: dict = field(default_factory=dict)        # name -> GlobalVar
    functions: dict = field(default_factory=dict)      # name -> Function
    kernels: dict = field(default_factory=dict)        # name -> KernelInfo
    compile_options: list = field(default_factory=list)  # e.g. ['air.compile.fast_math_disable']
    air_version: tuple = ()
    language_version: tuple = ()
    function_constants: list = field(default_factory=list)  # raw entries of !air.function_constants
    static_inits: list = field(default_factory=list)   # names of functions in section "air.static_init"
    metadata: dict = field(default_factory=dict)       # '!123' -> raw text (lazily usable)
    # [additive, parser] '#N' -> raw text of `attributes #N = { ... }` (referenced groups only
    # for load_kernel). Function.attrs / call extra['attrs'] contain the '#N' references.
    attr_groups: dict = field(default_factory=dict)
    # parse_module: the text parsed (load_kernel leaves it empty: source_path holds the text)
    text: str = ""

    def resolve(self, t: Type) -> Type:
        """Resolve NamedTypeRef to its StructType (one level)."""
        if isinstance(t, NamedTypeRef):
            return self.types[t.name]
        return t
