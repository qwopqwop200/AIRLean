"""Parser for textual LLVM 14 IR (typed pointers) as emitted by Apple's Metal compiler (AIR).

Public API
----------
parse_module(text, path="") -> Module
    Full parse of a module.
load_kernel(ll_path, kernel) -> Module
    Fast path for huge files: uses a cached byte-offset index of the file and parses only the
    kernel, its transitive callees (definitions and declarations, including functions reached
    through constant-expression casts), the globals / named types / attribute groups it
    references, the static initialisers (section "air.static_init" or @llvm.global_ctors) and
    the kernel's metadata.  The result is a self-contained Module with exactly one entry in
    Module.kernels.
list_kernels(ll_path) -> list[str]
    Kernel names in `!air.kernel` order.
build_index(ll_path, use_cache=True) -> FileIndex

Conventions (see ast.py): local/global/type names are stored without sigil and unquoted;
named struct types are referenced as NamedTypeRef everywhere (also inside other struct types,
which is what makes recursive types possible) and Module.types maps name -> StructType.
Anything not understood raises `Unsupported` whose message starts with "<path>:<line>: ";
the exception also carries `.line`, `.path` and `.reason` (message without location).
Unknown attributes are kept as raw strings.  Instruction metadata attachments are kept in
Instr.extra['md'] (name -> raw text, e.g. {'tbaa': '!73'}).

Additive conventions beyond ast.py (documented here, all optional for consumers):
  * Module.attr_groups (field added to ast.py): '#N' -> raw text of `attributes #N = {...}`.
  * Module.language_version = ('Metal', 4, 1, 0); air_version = (2, 9, 0).
  * Module.function_constants entries: {'global', 'type', 'name', 'index'} (load_kernel keeps
    only entries whose global is in the loaded module).
  * Variadic declarations get '...' in Function.attrs (variadic definitions -> Unsupported).
  * The unnamed entry block gets its implicit LLVM number as label (e.g. '4' after %0..%3).
  * Module.metadata additionally holds named metadata under '!name' (e.g. '!air.kernel').
  * call: extra['tail'] ('tail'|'musttail'|'notail'), extra['attrs'] (call-site function
    attributes incl. '#N'), extra['arg_attrs'] (tuple per argument), extra['ret_attrs'],
    extra['callee_value'] (the ConstExpr when the callee is a cast of a function).
  * load/store: extra['align'] (int|None); flags may contain 'volatile'.
  * alloca: extra['alloc_ty'], extra['align'], extra['addrspace'] (int).
  * atomicrmw/cmpxchg/fence: extra['ordering'] (cmpxchg: (success, failure)), extra['scope'].
  * Instr.ty for icmp/fcmp is i1 (or <N x i1>); for GEP it is the computed result pointer type.
  * Unsupported attributes: e.line, e.path, e.reason.
"""
from __future__ import annotations

import hashlib
import mmap
import os
import pickle
import re
import struct
from array import array
from dataclasses import dataclass, field
from pathlib import Path

from .ast import BINOPS as _BINOPS
from .ast import CASTS as _CASTS
from .ast import (
    INDIRECT_CALLEE,
    ArrType,
    Block,
    ConstAgg,
    ConstExpr,
    ConstFloat,
    ConstInt,
    ConstNull,
    FloatType,
    Function,
    FuncType,
    GlobalRef,
    GlobalVar,
    Instr,
    IntType,
    KernelArg,
    KernelInfo,
    LabelType,
    Local,
    MetadataType,
    MetadataValue,
    Module,
    NamedTypeRef,
    Param,
    Poison,
    PtrType,
    StructType,
    Undef,
    Unsupported,
    VecType,
    VoidType,
    ZeroInit,
)

__all__ = ["parse_module", "load_kernel", "list_kernels", "build_index", "FileIndex",
           "Unsupported", "MDRef"]

# --------------------------------------------------------------------------- lexer

_TOKEN_RE = re.compile(r'''
    [%@]"[^"]*"
  | [%@][-A-Za-z$._0-9]+
  | !"[^"]*"
  | !\d+
  | ![A-Za-z$._-][-A-Za-z$._0-9]*
  | !
  | \#\d+
  | c"[^"]*"
  | "[^"]*"
  | 0x[KLMHR]?[0-9A-Fa-f]+
  | [su]0x[0-9A-Fa-f]+
  | [-+]?\d+(?:\.\d*)?(?:[eE][-+]?\d+)?
  | [A-Za-z_][A-Za-z0-9_.]*
  | \.\.\.
  | ;.*
  | \S
''', re.X)

_findall = _TOKEN_RE.findall
_LABEL_RE = re.compile(r'^([-A-Za-z$._0-9]+|"[^"]*"):')
_HEX_ESC = re.compile(r'\\([0-9A-Fa-f]{2})')


def _tokenize(line: str) -> list:
    toks = _findall(line)
    if ';' in line and toks and toks[-1][0] == ';':
        toks.pop()
    return toks


def _unesc(s: str) -> str:
    if '\\' not in s:
        return s
    return _HEX_ESC.sub(lambda m: chr(int(m.group(1), 16)), s.replace('\\\\', '\\5C'))


def _name(tok: str) -> str:
    """'%foo' / '@"a b"' -> 'foo' / 'a b'."""
    if tok[1] == '"':
        return _unesc(tok[2:-1])
    return tok[1:]


class MDRef(int):
    """Reference to a numbered metadata node (!N) inside parsed metadata."""
    def __repr__(self) -> str:
        return f"!{int(self)}"


def _unsup(msg: str, line: int, path: str) -> Unsupported:
    e = Unsupported(f"{path}:{line}: {msg}")
    e.line, e.path, e.reason = line, path, msg
    return e


# --------------------------------------------------------------------------- constants/tables

_I = {}


def _int_ty(bits: int) -> IntType:
    t = _I.get(bits)
    if t is None:
        t = _I[bits] = IntType(bits)
    return t


I1, I32, I64 = _int_ty(1), _int_ty(32), _int_ty(64)
VOID, LABEL, META = VoidType(), LabelType(), MetadataType()
_FLOAT_TYPES = {k: FloatType(k) for k in ("half", "bfloat", "float", "double")}
_BAD_TYPES = {"x86_fp80", "fp128", "ppc_fp128", "x86_mmx", "x86_amx", "token", "ptr", "opaque"}
_TYPE_WORDS = {"void", "label", "metadata"} | set(_FLOAT_TYPES) | _BAD_TYPES

_FMF = {"nnan", "ninf", "nsz", "arcp", "contract", "afn", "reassoc", "fast"}
_INT_FLAGS = {"nuw", "nsw", "exact"}
_ICMP = {"eq", "ne", "ugt", "uge", "ult", "ule", "sgt", "sge", "slt", "sle"}
_FCMP = {"false", "oeq", "ogt", "oge", "olt", "ole", "one", "ord", "ueq", "ugt", "uge", "ult",
         "ule", "une", "uno", "true"}
_ORDERINGS = {"unordered", "monotonic", "acquire", "release", "acq_rel", "seq_cst"}
_RMW_OPS = {"xchg", "add", "sub", "and", "nand", "or", "xor", "max", "min", "umax", "umin",
            "fadd", "fsub", "fmax", "fmin"}
_VALUE_KW = {"true", "false", "null", "undef", "poison", "zeroinitializer", "none",
             "getelementptr", "blockaddress", "dso_local_equivalent", "no_cfi", "asm",
             "select", "icmp", "fcmp", "extractelement", "insertelement", "shufflevector",
             "extractvalue", "insertvalue", "fneg"} | _BINOPS | _CASTS

_ATTR_STOP = {"section", "partition", "comdat", "gc", "prefix", "prologue", "personality",
              "to", "x", "label", "addrspace"}

_FS_CACHE: dict = {}


def _fs(items) -> frozenset:
    k = tuple(items)
    f = _FS_CACHE.get(k)
    if f is None:
        f = _FS_CACHE[k] = frozenset(k)
    return f


_EMPTY = frozenset()

_NARROW = {"float": (8, 23), "half": (5, 10), "bfloat": (8, 7)}


def _float_bits(tok: str, ty: FloatType):
    """Exact bit pattern of an LLVM float literal for type `ty`; returns (bits, error_or_None)."""
    k = ty.kind
    if tok[:2] == '0x':
        p = tok[2]
        if p in 'KLM':
            return 0, f"unsupported 80/128-bit float literal {tok}"
        if p == 'H' or p == 'R':
            want = 'half' if p == 'H' else 'bfloat'
            if k != want:
                return 0, f"float literal {tok} is not valid for type {k}"
            b = int(tok[3:], 16)
            if b >= 1 << 16:
                return 0, f"float literal {tok} too wide"
            return b, None
        d = int(tok[2:], 16)
        if d >= 1 << 64:
            return 0, f"hex double literal {tok} too wide"
    else:
        try:
            x = float(tok)
        except ValueError:
            return 0, f"bad float literal {tok}"
        d = struct.unpack('<Q', struct.pack('<d', x))[0]
    if k == 'double':
        return d, None
    ebits, mbits = _NARROW[k]
    sign, exp, mant = d >> 63, (d >> 52) & 0x7FF, d & ((1 << 52) - 1)
    if exp == 0x7FF:                       # inf / nan: truncate payload, must be exact
        shift = 52 - mbits
        if mant & ((1 << shift) - 1):
            return 0, f"float literal {tok} not exactly representable as {k}"
        return (sign << (ebits + mbits)) | (((1 << ebits) - 1) << mbits) | (mant >> shift), None
    x = struct.unpack('<d', struct.pack('<Q', d))[0]
    try:
        if k == 'half':
            b = struct.pack('<e', x)
            if struct.unpack('<e', b)[0] != x:
                raise OverflowError
            return struct.unpack('<H', b)[0], None
        b = struct.pack('<f', x)
        if struct.unpack('<f', b)[0] != x:
            raise OverflowError
        fb = struct.unpack('<I', b)[0]
        if k == 'float':
            return fb, None
        if fb & 0xFFFF:                     # bfloat
            raise OverflowError
        return fb >> 16, None
    except (OverflowError, struct.error):
        return 0, f"float literal {tok} not exactly representable as {k}"


# --------------------------------------------------------------------------- parser core

class _Ctx:
    """Per-parse shared state: named types, collected references, path."""

    def __init__(self, path: str = "", types: dict | None = None):
        self.path = path
        self.types = types if types is not None else {}
        self.grefs: set = set()        # global / function names referenced
        self.trefs: set = set()        # named types referenced
        self.arefs: set = set()        # attribute groups referenced ('#N')
        self.mrefs: set = set()        # metadata node ids referenced (only from md parsing)


class _P:
    """Recursive-descent parser over the token list of one logical line."""

    __slots__ = ("ctx", "t", "i", "n", "line")

    def __init__(self, ctx: _Ctx):
        self.ctx = ctx
        self.t: list = []
        self.i = 0
        self.n = 0
        self.line = 0

    def reset(self, toks: list, line: int):
        self.t, self.i, self.n, self.line = toks, 0, len(toks), line

    # ---------------------------------------------------------------- helpers
    def err(self, msg: str):
        raise _unsup(msg, self.line, self.ctx.path)

    def peek(self, k: int = 0) -> str:
        j = self.i + k
        return self.t[j] if j < self.n else ""

    def next(self) -> str:
        if self.i >= self.n:
            self.err("unexpected end of line")
        t = self.t[self.i]
        self.i += 1
        return t

    def expect(self, tok: str):
        if self.i >= self.n or self.t[self.i] != tok:
            self.err(f"expected '{tok}' but found '{self.peek() or '<eol>'}'")
        self.i += 1

    def accept(self, tok: str) -> bool:
        if self.i < self.n and self.t[self.i] == tok:
            self.i += 1
            return True
        return False

    def name(self, tok: str | None = None) -> str:
        """`tok` (default: the next token) as a local or global name, without its sigil."""
        t = self.next() if tok is None else tok
        if len(t) < 2 or t[0] not in '%@':
            self.err(f"expected a name, found '{t}'")
        return _name(t)

    def int_tok(self) -> int:
        t = self.next()
        try:
            return int(t)
        except ValueError:
            self.err(f"expected integer, found '{t}'")

    def balanced(self) -> str:
        """Consume a balanced (...) / {...} / [...] group starting at the current token."""
        start = self.i
        opn = self.next()
        close = {'(': ')', '{': '}', '[': ']', '<': '>'}.get(opn)
        if close is None:
            self.err(f"expected a bracket, found '{opn}'")
        depth = 1
        while depth:
            t = self.next()
            if t == opn:
                depth += 1
            elif t == close:
                depth -= 1
        return " ".join(self.t[start:self.i])

    def resolve(self, t):
        if isinstance(t, NamedTypeRef):
            s = self.ctx.types.get(t.name)
            if s is None:
                self.err(f"undefined type %{t.name}")
            return s
        return t

    # ---------------------------------------------------------------- types
    def ty(self):
        t = self.next()
        c = t[0]
        if c == 'i' and t[1:].isdigit():
            if not 0 < len(t) - 1 <= 8 or not 0 < int(t[1:]) <= 1 << 23:   # LLVM's widths
                self.err(f"bad integer type '{t}'")
            base = _int_ty(int(t[1:]))
        elif c == '%':
            name = self.name(t)
            self.ctx.trefs.add(name)
            base = NamedTypeRef(name)
        elif t in _FLOAT_TYPES:
            base = _FLOAT_TYPES[t]
        elif t == 'void':
            base = VOID
        elif t == '{':
            base = self._struct_body(False)
        elif t == '<':
            if self.peek() == '{':
                self.i += 1
                base = self._struct_body(True)
                self.expect('>')
            else:
                n = self.int_tok()
                if self.peek() == 'vscale':
                    self.err("scalable vectors are not supported")
                self.expect('x')
                e = self.ty()
                self.expect('>')
                base = VecType(n, e)
        elif t == '[':
            n = self.int_tok()
            self.expect('x')
            e = self.ty()
            self.expect(']')
            base = ArrType(n, e)
        elif t == 'label':
            base = LABEL
        elif t == 'metadata':
            base = META
        elif t == 'ptr':
            self.err("opaque pointer type 'ptr' is not supported (expected LLVM 14 typed pointers)")
        else:
            self.err(f"unknown type '{t}'")
        t, n = self.t, self.n
        while self.i < n:
            k = t[self.i]
            if k == '*':
                self.i += 1
                base = PtrType(base, 0)
            elif (k == 'addrspace' and self.i + 4 < n and t[self.i + 1] == '('
                  and t[self.i + 2].isdecimal() and t[self.i + 3] == ')' and t[self.i + 4] == '*'):
                base = PtrType(base, int(t[self.i + 2]))
                self.i += 5
            elif k == '(':
                self.i += 1
                params, va = [], False
                if not self.accept(')'):
                    while True:
                        if self.accept('...'):
                            va = True
                        else:
                            params.append(self.ty())
                        if self.accept(')'):
                            break
                        self.expect(',')
                base = FuncType(base, tuple(params), va)
            else:
                break
        return base

    def _struct_body(self, packed: bool) -> StructType:
        fields = []
        if not self.accept('}'):
            while True:
                fields.append(self.ty())
                if self.accept('}'):
                    break
                self.expect(',')
        return StructType(tuple(fields), packed)

    @staticmethod
    def is_type_start(t: str) -> bool:
        c = t[0]
        return (c == '%' or c == '{' or c == '[' or c == '<' or t in _TYPE_WORDS
                or (c == 'i' and t[1:].isdigit()))

    # ---------------------------------------------------------------- attributes
    def attrs(self) -> tuple:
        """Consume parameter / return / function attributes (raw strings)."""
        out = []
        t = self.t
        while self.i < self.n:
            k = t[self.i]
            c = k[0]
            if c == '"':
                self.i += 1
                if self.i + 1 < self.n and t[self.i] == '=':
                    k = k + '=' + t[self.i + 1]
                    self.i += 2
                out.append(k)
            elif c == '#':
                self.i += 1
                self.ctx.arefs.add(k)
                out.append(k)
            elif (c.isalpha() or c == '_') and '"' not in k and k not in _VALUE_KW \
                    and k not in _ATTR_STOP and not self.is_type_start(k) \
                    and not (c in 'su' and k[1:3] == '0x'):
                self.i += 1
                nk = self.peek()
                if nk == '(':
                    k = k + self.balanced().replace(' ', '')
                elif k in ('align', 'cc', 'alignstack') and nk[:1].isdigit():
                    k = k + ' ' + nk
                    self.i += 1
                out.append(k)
            else:
                break
        return tuple(out)

    # ---------------------------------------------------------------- values
    def tv(self):
        ty = self.ty()
        return self.value(ty)

    def value(self, ty):
        t = self.next()
        c = t[0]
        if c == '%':
            return Local(self.name(t), ty)
        if c == '@':
            name = self.name(t)
            self.ctx.grefs.add(name)
            return GlobalRef(name, ty)
        if c.isdigit() or c == '-' or c == '+':
            return self._num(t, ty)
        if t == 'undef':
            return Undef(ty)
        if t == 'poison':
            return Poison(ty)
        if t == 'zeroinitializer':
            return ZeroInit(ty)
        if t == 'null':
            if not isinstance(ty, PtrType):
                self.err(f"null constant of non-pointer type {ty}")
            return ConstNull(ty)
        if t == 'true' or t == 'false':
            if not isinstance(ty, IntType) or ty.bits != 1:
                self.err(f"boolean constant of type {ty}")
            return ConstInt(ty, 1 if t == 'true' else 0)
        if t == '<':
            if self.peek() == '{':
                self.i += 1
                elems = self._agg_elems('}')
                self.expect('>')
                return ConstAgg(ty, elems)
            return ConstAgg(ty, self._agg_elems('>'))
        if t == '[':
            return ConstAgg(ty, self._agg_elems(']'))
        if t == '{':
            return ConstAgg(ty, self._agg_elems('}'))
        if c == 'c' and t[1:2] == '"':
            return self._cstring(t, ty)
        if (c == 's' or c == 'u') and t[1:3] == '0x':
            if not isinstance(ty, IntType):
                self.err(f"integer literal {t} for type {ty}")
            if not t[3:] or t[3:].strip('0123456789abcdefABCDEF'):
                self.err(f"bad integer literal '{t}'")
            v = int(t[3:], 16)
            if c == 's' and v >= 1 << (ty.bits - 1):
                v -= 1 << ty.bits
            return ConstInt(ty, v)
        if t in _CASTS or t == 'getelementptr' or t in _BINOPS or t in ('icmp', 'fcmp', 'select'):
            return self._constexpr(t, ty)
        if t in _VALUE_KW:
            self.err(f"unsupported constant '{t}'")
        self.err(f"unexpected token '{t}' where a value of type {ty} was expected")

    def _num(self, t: str, ty):
        if isinstance(ty, IntType):
            try:
                return ConstInt(ty, int(t))
            except ValueError:
                self.err(f"bad integer literal '{t}' for {ty}")
        if isinstance(ty, FloatType):
            bits, e = _float_bits(t, ty)
            if e:
                self.err(e)
            return ConstFloat(ty, bits)
        self.err(f"numeric literal '{t}' for non-numeric type {ty}")

    def _agg_elems(self, close: str) -> tuple:
        elems = []
        if not self.accept(close):
            while True:
                elems.append(self.tv())
                if self.accept(close):
                    break
                self.expect(',')
        return tuple(elems)

    def _cstring(self, t: str, ty):
        raw = t[2:-1]
        out, j = [], 0
        while j < len(raw):
            ch = raw[j]
            if ch == '\\':
                h = raw[j + 1:j + 3]
                if h[:1] == '\\':
                    out.append(92)
                    j += 2
                elif len(h) == 2 and not h.strip('0123456789abcdefABCDEF'):
                    out.append(int(h, 16))
                    j += 3
                else:
                    self.err(f"bad escape in string constant {t}")
            else:
                out.extend(ch.encode('utf-8'))
                j += 1
        if not isinstance(ty, ArrType) or ty.n != len(out):
            self.err(f"string constant of length {len(out)} does not match type {ty}")
        i8 = _int_ty(8)
        return ConstAgg(ty, tuple(ConstInt(i8, b) for b in out))

    def _constexpr(self, op: str, ty):
        flags = []
        if op in _CASTS:
            self.expect('(')
            v = self.tv()
            self.expect('to')
            dst = self.ty()
            self.expect(')')
            return ConstExpr(op, dst, (v,))
        if op == 'getelementptr':
            if self.accept('inbounds'):
                flags.append('inbounds')
            self.expect('(')
            src = self.ty()
            self.expect(',')
            args = [self.tv()]
            while self.accept(','):
                if self.peek() == 'inrange':
                    self.err("getelementptr 'inrange' is not supported")
                args.append(self.tv())
            self.expect(')')
            rty = self.gep_type(src, args)
            return ConstExpr(op, rty, tuple(args), _fs(flags), (("src_ty", src),))
        if op in ('icmp', 'fcmp'):
            pred = self.next()
            self.expect('(')
            a = self.tv()
            self.expect(',')
            b = self.tv()
            self.expect(')')
            return ConstExpr(op, self._cmp_ty(a.ty), (a, b), _EMPTY, (("pred", pred),))
        if op == 'select':
            self.expect('(')
            c = self.tv()
            self.expect(',')
            a = self.tv()
            self.expect(',')
            b = self.tv()
            self.expect(')')
            return ConstExpr(op, a.ty, (c, a, b))
        # binary operator
        while self.peek() in _INT_FLAGS:
            flags.append(self.next())
        self.expect('(')
        a = self.tv()
        self.expect(',')
        b = self.tv()
        self.expect(')')
        return ConstExpr(op, a.ty, (a, b), _fs(flags))

    @staticmethod
    def _cmp_ty(t):
        return VecType(t.n, I1) if isinstance(t, VecType) else I1

    def gep_type(self, src, args):
        cur = src
        for v in args[2:] if len(args) > 1 else ():
            cur = self.resolve(cur)
            if isinstance(cur, StructType):
                if not isinstance(v, ConstInt):
                    self.err("getelementptr struct index must be a constant integer")
                if not 0 <= v.value < len(cur.fields):
                    self.err(f"getelementptr struct index {v.value} out of range")
                cur = cur.fields[v.value]
            elif isinstance(cur, (ArrType, VecType)):
                cur = cur.elem
            else:
                self.err(f"getelementptr indexes into non-aggregate type {cur}")
        bt = args[0].ty
        vec_n = None
        if isinstance(bt, VecType):
            vec_n, bt = bt.n, bt.elem
        if not isinstance(bt, PtrType):
            self.err(f"getelementptr base is not a pointer: {bt}")
        for v in args[1:]:
            vt = getattr(v, 'ty', None)
            if isinstance(vt, VecType):
                vec_n = vt.n
        r = PtrType(cur, bt.addrspace)
        return VecType(vec_n, r) if vec_n else r

    # ---------------------------------------------------------------- metadata
    def md_operand_text(self) -> str:
        """Consume a metadata operand (!N, !"s", !{...}, !DIFoo(...)) and return its text."""
        start = self.i
        t = self.next()
        if t == '!':
            if self.peek() != '{':
                self.err("malformed metadata operand")
            self.balanced()
        elif t[0] == '!' and self.peek() == '(':
            self.balanced()
        elif t[0] != '!':
            self.err(f"expected metadata, found '{t}'")
        return " ".join(self.t[start:self.i])

    def md_tail(self, ins: Instr, allow_align: bool = False):
        t = self.t
        while self.i < self.n:
            if t[self.i] != ',' or self.i + 1 >= self.n:
                self.err(f"unexpected trailing token '{t[self.i]}' in '{ins.op}'")
            k = t[self.i + 1]
            if k == 'align' and allow_align:
                self.i += 2
                ins.extra['align'] = self.int_tok()
            elif k[0] == '!' and len(k) > 1 and k[1] != '"':
                self.i += 2
                md = ins.extra.get('md')
                if md is None:
                    md = ins.extra['md'] = {}
                md[k[1:]] = self.md_operand_text()
            else:
                self.err(f"unexpected trailing operand '{k}' in '{ins.op}'")

    def md_item(self):
        """One element inside a generic metadata tuple !{...}."""
        t = self.peek()
        if t == 'null':
            self.i += 1
            return None
        if t[:2] == '!"':
            self.i += 1
            return _unesc(t[2:-1])
        if t == '!':
            self.i += 1
            self.expect('{')
            return self.md_tuple_body()
        if t[:1] == '!':
            if t[1:].isdigit():
                self.i += 1
                self.ctx.mrefs.add(int(t[1:]))
                return MDRef(int(t[1:]))
            return self.md_operand_text()          # specialized node, keep raw
        return self.tv()

    def md_tuple_body(self) -> list:
        items = []
        if not self.accept('}'):
            while True:
                items.append(self.md_item())
                if self.accept('}'):
                    break
                self.expect(',')
        return items

    # ---------------------------------------------------------------- instructions
    def flags_from(self, allowed) -> frozenset:
        fl = []
        t = self.t
        while self.i < self.n and t[self.i] in allowed:
            fl.append(t[self.i])
            self.i += 1
        return _fs(fl) if fl else _EMPTY

    def instr(self, res: str | None) -> Instr:
        op = self.next()
        if op in ('tail', 'musttail', 'notail'):
            self.expect('call')
            return self.i_call(res, op)
        if op in _BINOPS:
            fl = self.flags_from(_INT_FLAGS if op[0] != 'f' else _FMF)
            ty = self.ty()
            a = self.value(ty)
            self.expect(',')
            b = self.value(ty)
            ins = Instr(op, res, ty, [a, b], fl, line=self.line)
        elif op in _CASTS:
            v = self.tv()
            self.expect('to')
            ty = self.ty()
            ins = Instr(op, res, ty, [v], line=self.line)
        else:
            m = _INSTR.get(op)
            if m is None:
                self.err(f"unsupported instruction '{op}'")
            ins = m(self, res, op)
            if ins.op == 'call':
                return ins
        self.md_tail(ins, ins.op in ('load', 'store', 'alloca', 'atomicrmw', 'cmpxchg'))
        return ins

    def i_fneg(self, res, op):
        fl = self.flags_from(_FMF)
        v = self.tv()
        return Instr(op, res, v.ty, [v], fl, line=self.line)

    def i_freeze(self, res, op):
        v = self.tv()
        return Instr(op, res, v.ty, [v], line=self.line)

    def i_cmp(self, res, op):
        fl = self.flags_from(_FMF) if op == 'fcmp' else _EMPTY
        pred = self.next()
        if pred not in (_ICMP if op == 'icmp' else _FCMP):
            self.err(f"unknown {op} predicate '{pred}'")
        ty = self.ty()
        a = self.value(ty)
        self.expect(',')
        b = self.value(ty)
        return Instr(op, res, self._cmp_ty(ty), [a, b], fl, pred, line=self.line)

    def i_select(self, res, op):
        fl = self.flags_from(_FMF)
        c = self.tv()
        self.expect(',')
        a = self.tv()
        self.expect(',')
        b = self.tv()
        return Instr(op, res, a.ty, [c, a, b], fl, line=self.line)

    def i_phi(self, res, op):
        fl = self.flags_from(_FMF)
        ty = self.ty()
        inc = []
        while True:
            self.expect('[')
            v = self.value(ty)
            self.expect(',')
            lab = self.next()
            if lab[0] != '%':
                self.err(f"bad phi label '{lab}'")
            self.expect(']')
            inc.append((v, self.name(lab)))
            if self.peek() == ',' and self.peek(1) == '[':
                self.i += 1
                continue
            break
        return Instr(op, res, ty, [], fl, extra={'incoming': inc}, line=self.line)

    def i_gep(self, res, op):
        fl = self.flags_from(('inbounds',))
        src = self.ty()
        self.expect(',')
        args = [self.tv()]
        t = self.t
        while self.i + 1 < self.n and t[self.i] == ',' and t[self.i + 1][0] != '!':
            self.i += 1
            if self.peek() == 'inrange':
                self.err("getelementptr 'inrange' is not supported")
            args.append(self.tv())
        return Instr(op, res, self.gep_type(src, args), args, fl,
                     extra={'src_ty': src}, line=self.line)

    def i_load(self, res, op):
        if self.peek() == 'atomic':
            self.err("atomic load is not supported")
        fl = self.flags_from(('volatile',))
        ty = self.ty()
        self.expect(',')
        p = self.tv()
        return Instr(op, res, ty, [p], fl, extra={'align': None}, line=self.line)

    def i_store(self, res, op):
        if self.peek() == 'atomic':
            self.err("atomic store is not supported")
        fl = self.flags_from(('volatile',))
        v = self.tv()
        self.expect(',')
        p = self.tv()
        return Instr(op, None, None, [v, p], fl, extra={'align': None}, line=self.line)

    def i_alloca(self, res, op):
        fl = self.flags_from(('inalloca', 'swifterror'))
        aty = self.ty()
        args, align, asp = [], None, 0
        t = self.t
        while self.i + 1 < self.n and t[self.i] == ',' and t[self.i + 1][0] != '!':
            self.i += 1
            k = self.peek()
            if k == 'align':
                self.i += 1
                align = self.int_tok()
            elif k == 'addrspace':
                self.i += 1
                self.expect('(')
                asp = self.int_tok()
                self.expect(')')
            else:
                args.append(self.tv())
        return Instr(op, res, PtrType(aty, asp), args, fl,
                     extra={'alloc_ty': aty, 'align': align, 'addrspace': asp}, line=self.line)

    def i_call(self, res, tail):
        fl = self.flags_from(_FMF)
        pre = self.attrs()            # calling convention + return attributes
        if self.peek() == 'addrspace':
            self.err("call with explicit addrspace is not supported")
        rty = self.ty()
        ck = self.peek()
        callee_val = fn_ptr = None
        if ck[:1] == '@':
            self.i += 1
            callee = self.name(ck)
            self.ctx.grefs.add(callee)
        elif ck[:1] == '%':
            # a call of INDIRECT_CALLEE with the function pointer first (ast.INDIRECT_CALLEE)
            self.i += 1
            callee, fn_ptr = INDIRECT_CALLEE, self.name(ck)
        elif ck == 'asm':
            self.err("inline asm is not supported")
        elif ck in _CASTS:
            self.i += 1
            callee_val = self._constexpr(ck, None)
            inner = callee_val.args[0]
            while isinstance(inner, ConstExpr) and inner.op in _CASTS:
                inner = inner.args[0]
            if not isinstance(inner, GlobalRef):
                self.err("call through a constant expression that is not a cast of a function")
            callee = inner.name
        else:
            self.err(f"unsupported callee '{ck}'")
        self.expect('(')
        args, aattrs = [], []
        if not self.accept(')'):
            while True:
                if self.peek() == 'metadata':
                    self.i += 1
                    if self.peek()[:1] == '!':
                        txt = self.md_operand_text()
                    else:
                        s = self.i
                        self.tv()
                        txt = " ".join(self.t[s:self.i])
                    args.append(MetadataValue(txt))
                    aattrs.append(())
                else:
                    aty = self.ty()
                    aattrs.append(self.attrs())
                    args.append(self.value(aty))
                if self.accept(')'):
                    break
                self.expect(',')
        fattrs = self.attrs()
        if self.peek() == '[':
            self.err("call operand bundles are not supported")
        if isinstance(rty, FuncType):
            fn_ty, ret = rty, rty.ret
        else:
            ret = rty
            fn_ty = FuncType(ret, tuple(META if isinstance(a, MetadataValue) else a.ty
                                        for a in args), False)
        if fn_ptr is not None:
            args, aattrs = [Local(fn_ptr, PtrType(fn_ty, 0)), *args], [(), *aattrs]
        extra = {'callee': callee, 'fn_ty': fn_ty}
        if tail:
            extra['tail'] = tail
        if fattrs:
            extra['attrs'] = fattrs
        if pre:
            extra['ret_attrs'] = pre
        if any(aattrs):
            extra['arg_attrs'] = tuple(aattrs)
        if callee_val is not None:
            extra['callee_value'] = callee_val
        is_void = isinstance(ret, VoidType)
        ins = Instr('call', None if is_void else res, None if is_void else ret, args, fl,
                    extra=extra, line=self.line)
        if is_void and res is not None:
            self.err("void call cannot have a result")
        self.md_tail(ins)
        return ins

    def i_br(self, res, op):
        if self.accept('label'):
            return Instr('br', None, None, [], extra={'target': self.name()},
                         line=self.line)
        c = self.tv()
        self.expect(',')
        self.expect('label')
        tl = self.name()
        self.expect(',')
        self.expect('label')
        fl = self.name()
        return Instr('condbr', None, None, [c], extra={'true': tl, 'false': fl}, line=self.line)

    def i_switch(self, res, op):
        c = self.tv()
        self.expect(',')
        self.expect('label')
        d = self.name()
        self.expect('[')
        cases = []
        while not self.accept(']'):
            v = self.tv()
            if not isinstance(v, ConstInt):
                self.err("switch case value is not an integer constant")
            self.expect(',')
            self.expect('label')
            cases.append((v.value, self.name()))
        return Instr('switch', None, None, [c], extra={'default': d, 'cases': cases},
                     line=self.line)

    def i_ret(self, res, op):
        if self.accept('void'):
            return Instr('ret', None, None, [], line=self.line)
        return Instr('ret', None, None, [self.tv()], line=self.line)

    def i_unreachable(self, res, op):
        return Instr('unreachable', None, None, [], line=self.line)

    def i_extractelement(self, res, op):
        v = self.tv()
        self.expect(',')
        idx = self.tv()
        if not isinstance(v.ty, VecType):
            self.err("extractelement of non-vector")
        return Instr(op, res, v.ty.elem, [v, idx], line=self.line)

    def i_insertelement(self, res, op):
        v = self.tv()
        self.expect(',')
        e = self.tv()
        self.expect(',')
        idx = self.tv()
        return Instr(op, res, v.ty, [v, e, idx], line=self.line)

    def i_shufflevector(self, res, op):
        a = self.tv()
        self.expect(',')
        b = self.tv()
        self.expect(',')
        mty = self.ty()
        if not isinstance(mty, VecType):
            self.err("shufflevector mask is not a vector")
        k = self.next()
        if k == 'zeroinitializer':
            mask = [0] * mty.n
        elif k in ('undef', 'poison'):
            mask = [-1] * mty.n
        elif k == '<':
            mask = []
            while True:
                self.ty()
                e = self.next()
                if e in ('undef', 'poison'):
                    mask.append(-1)
                else:
                    try:
                        mask.append(int(e))
                    except ValueError:
                        self.err(f"bad shufflevector mask element '{e}'")
                if self.accept('>'):
                    break
                self.expect(',')
            if len(mask) != mty.n:
                self.err("shufflevector mask length mismatch")
        else:
            self.err(f"unsupported shufflevector mask '{k}'")
        if not isinstance(a.ty, VecType):
            self.err("shufflevector of non-vector")
        return Instr(op, res, VecType(len(mask), a.ty.elem), [a, b], extra={'mask': mask},
                     line=self.line)

    def _indices(self) -> list:
        idx = []
        t = self.t
        while self.i + 1 < self.n and t[self.i] == ',' and t[self.i + 1][0] != '!':
            self.i += 1
            idx.append(self.int_tok())
        if not idx:
            self.err("missing aggregate indices")
        return idx

    def _agg_index_type(self, ty, idx):
        for k in idx:
            ty = self.resolve(ty)
            if isinstance(ty, StructType):
                if not 0 <= k < len(ty.fields):
                    self.err(f"aggregate index {k} out of range for {ty}")
                ty = ty.fields[k]
            elif isinstance(ty, ArrType):
                ty = ty.elem
            else:
                self.err(f"aggregate index into non-aggregate {ty}")
        return ty

    def i_extractvalue(self, res, op):
        a = self.tv()
        idx = self._indices()
        return Instr(op, res, self._agg_index_type(a.ty, idx), [a], extra={'indices': idx},
                     line=self.line)

    def i_insertvalue(self, res, op):
        a = self.tv()
        self.expect(',')
        e = self.tv()
        idx = self._indices()
        self._agg_index_type(a.ty, idx)
        return Instr(op, res, a.ty, [a, e], extra={'indices': idx}, line=self.line)

    def _scope_ordering(self, extra: dict, n: int = 1):
        if self.peek() == 'syncscope':
            self.i += 1
            self.expect('(')
            extra['scope'] = self.next().strip('"')
            self.expect(')')
        ords = []
        for _ in range(n):
            o = self.next()
            if o not in _ORDERINGS:
                self.err(f"unknown atomic ordering '{o}'")
            ords.append(o)
        extra['ordering'] = ords[0] if n == 1 else tuple(ords)

    def i_atomicrmw(self, res, op):
        fl = self.flags_from(('volatile',))
        rop = self.next()
        if rop not in _RMW_OPS:
            self.err(f"unknown atomicrmw operation '{rop}'")
        p = self.tv()
        self.expect(',')
        v = self.tv()
        extra = {'op': rop, 'align': None}
        self._scope_ordering(extra)
        return Instr(op, res, v.ty, [p, v], fl, extra=extra, line=self.line)

    def i_cmpxchg(self, res, op):
        fl = self.flags_from(('weak', 'volatile'))
        p = self.tv()
        self.expect(',')
        c = self.tv()
        self.expect(',')
        nv = self.tv()
        extra = {'align': None}
        self._scope_ordering(extra, 2)
        return Instr(op, res, StructType((c.ty, I1)), [p, c, nv], fl, extra=extra,
                     line=self.line)

    def i_fence(self, res, op):
        extra = {}
        self._scope_ordering(extra)
        return Instr(op, None, None, [], extra=extra, line=self.line)

    def i_call_plain(self, res, op):
        return self.i_call(res, None)


_INSTR = {
    'fneg': _P.i_fneg, 'freeze': _P.i_freeze, 'icmp': _P.i_cmp, 'fcmp': _P.i_cmp,
    'select': _P.i_select, 'phi': _P.i_phi, 'getelementptr': _P.i_gep, 'load': _P.i_load,
    'store': _P.i_store, 'alloca': _P.i_alloca, 'call': _P.i_call_plain, 'br': _P.i_br,
    'switch': _P.i_switch, 'ret': _P.i_ret, 'unreachable': _P.i_unreachable,
    'extractelement': _P.i_extractelement, 'insertelement': _P.i_insertelement,
    'shufflevector': _P.i_shufflevector, 'extractvalue': _P.i_extractvalue,
    'insertvalue': _P.i_insertvalue, 'atomicrmw': _P.i_atomicrmw, 'cmpxchg': _P.i_cmpxchg,
    'fence': _P.i_fence,
}


# --------------------------------------------------------------------------- top-level entities

def _parse_type_def(p: _P, line: str, lineno: int):
    toks = _tokenize(line)
    p.reset(toks, lineno)
    name = p.name()
    p.expect('=')
    p.expect('type')
    if p.accept('opaque'):
        st = StructType((), False, name, True)
    elif p.peek() == '{':
        p.i += 1
        s = p._struct_body(False)
        st = StructType(s.fields, False, name)
    elif p.peek() == '<' and p.peek(1) == '{':
        p.i += 2
        s = p._struct_body(True)
        p.expect('>')
        st = StructType(s.fields, True, name)
    else:
        p.err("unsupported named type definition (only struct types are supported)")
    if p.i != p.n:
        p.err(f"trailing tokens in type definition: '{p.peek()}'")
    return name, st


_GLOBAL_SKIP = {"private", "internal", "available_externally", "linkonce", "weak", "common",
                "appending", "extern_weak", "linkonce_odr", "weak_odr", "external",
                "dso_local", "dso_preemptable", "default", "hidden", "protected",
                "dllimport", "dllexport", "unnamed_addr", "local_unnamed_addr"}
_LINKAGES = {"private", "internal", "available_externally", "linkonce", "weak", "common",
             "appending", "extern_weak", "linkonce_odr", "weak_odr", "external"}


def _parse_global(p: _P, line: str, lineno: int) -> GlobalVar:
    toks = _tokenize(line)
    p.reset(toks, lineno)
    name = p.name()
    p.expect('=')
    linkage, asp, ext_init = "", 0, False
    while True:
        k = p.next()
        if k in _GLOBAL_SKIP:
            if k in _LINKAGES:
                linkage = k
        elif k == 'addrspace':
            p.expect('(')
            asp = p.int_tok()
            p.expect(')')
        elif k == 'externally_initialized':
            ext_init = True
        elif k == 'global' or k == 'constant':
            break
        elif k in ('alias', 'ifunc'):
            p.err(f"global {k} is not supported")
        elif k == 'thread_local':
            p.err("thread_local globals are not supported")
        else:
            p.err(f"unexpected token '{k}' in global definition")
    is_const = k == 'constant'
    ty = p.ty()
    init = None
    if p.i < p.n and p.peek() != ',':
        init = p.value(ty)
    section = align = None
    while p.i < p.n:
        p.expect(',')
        k = p.next()
        if k == 'section':
            section = _unesc(p.next()[1:-1])
        elif k == 'align':
            align = p.int_tok()
        elif k == 'partition':
            p.next()
        elif k == 'comdat':
            if p.peek() == '(':
                p.balanced()
        elif k[0] == '!':
            p.md_operand_text()
        else:
            p.err(f"unexpected global attribute '{k}'")
    return GlobalVar(name, ty, asp, init, is_const, linkage, ext_init, section, align, lineno)


def _parse_fn_header(p: _P, line: str, lineno: int) -> tuple:
    """(the Function without its body, the number of its first unnamed body value)."""
    toks = _tokenize(line)
    p.reset(toks, lineno)
    kw = p.next()
    is_def = kw == 'define'
    p.attrs()                               # linkage, visibility, cconv, return attributes
    ret = p.ty()
    nt = p.next()
    if nt[0] != '@':
        p.err(f"expected function name, found '{nt}'")
    name = p.name(nt)
    p.expect('(')
    params = []
    num = 0
    vararg = False
    if not p.accept(')'):
        while True:
            if p.accept('...'):
                p.expect(')')
                if is_def:
                    p.err("variadic function definitions are not supported")
                vararg = True
                break
            pty = p.ty()
            pattrs = p.attrs()
            pn = p.peek()
            if pn[:1] == '%':
                p.i += 1
                pname = p.name(pn)
                if pname.isdigit():
                    num = int(pname) + 1
            else:
                pname = str(num)
                num += 1
            params.append(Param(pty, pname, pattrs))
            if p.accept(')'):
                break
            p.expect(',')
    fattrs, section = (['...'] if vararg else []), None
    while p.i < p.n:
        k = p.peek()
        if k == '{':
            p.i += 1
            if p.i != p.n:
                p.err("unexpected tokens after '{' in function header")
            break
        if k == 'section':
            p.i += 1
            section = _unesc(p.next()[1:-1])
        elif k == 'addrspace':
            p.i += 1
            p.balanced()
        elif k in ('prefix', 'prologue', 'personality'):
            p.err(f"function '{k}' data is not supported")
        elif k == 'gc':
            p.i += 2
        elif k == 'comdat':
            p.i += 1
            if p.peek() == '(':
                p.balanced()
        elif k[0] == '!' and k[1:2] != '"':
            p.i += 1
            p.md_operand_text()
        else:
            a = p.attrs()
            if not a:
                p.err(f"unexpected token '{k}' in function header")
            fattrs.extend(a)
    return Function(name, ret, params, [], not is_def, tuple(fattrs), section, lineno), num


def _parse_body(p: _P, f: Function, lines, first_lineno: int, next_num: int = 0):
    """Parse the body lines (after the header line, up to and excluding the closing '}')."""
    blocks = []
    cur = None
    pending = None           # accumulating multi-line switch: (tokens, lineno)
    for k, raw in enumerate(lines):
        lineno = first_lineno + k
        if pending is not None:
            toks = _tokenize(raw)
            pending[0].extend(toks)
            # the case list ends at the line holding the closing ']', which may be followed by
            # metadata attachments (`], !dbg !12` with -gline-tables-only)
            if ']' in toks:
                toks, ln = pending
                pending = None
                cur.instrs.append(_parse_instr_toks(p, toks, ln))
            continue
        s = raw.strip()
        if not s or s[0] == ';':
            continue
        if raw[0] != ' ' and raw[0] != '\t':
            m = _LABEL_RE.match(raw)
            if m is None:
                raise _unsup(f"unexpected line in function body: {s[:80]!r}", lineno, p.ctx.path)
            lab = m.group(1)
            cur = Block(_unesc(lab[1:-1]) if lab[0] == '"' else lab, [])
            blocks.append(cur)
            continue
        if cur is None:
            cur = Block(str(next_num), [])
            blocks.append(cur)
        toks = _tokenize(s)
        if toks[0] == 'switch' and ']' not in toks:
            pending = (toks, lineno)
            continue
        cur.instrs.append(_parse_instr_toks(p, toks, lineno))
    if pending is not None:
        raise _unsup("unterminated switch", pending[1], p.ctx.path)
    for b in blocks:
        if not b.instrs or b.instrs[-1].op not in _TERMINATORS:
            raise _unsup(f"block %{b.label} does not end in a supported terminator",
                         b.instrs[-1].line if b.instrs else first_lineno, p.ctx.path)
    f.blocks = blocks


_TERMINATORS = {'br', 'condbr', 'switch', 'ret', 'unreachable'}


def _parse_instr_toks(p: _P, toks: list, lineno: int) -> Instr:
    p.reset(toks, lineno)
    res = None
    if len(toks) > 1 and toks[1] == '=':
        if toks[0][0] != '%':
            p.err(f"bad result name '{toks[0]}'")
        res = p.name(toks[0])
        p.i = 2
    return p.instr(res)


def _parse_md_node(p: _P, text: str, lineno: int = 0):
    """Parse the RHS of a metadata definition. Returns a list for generic tuples, or the raw
    string for specialized nodes (!DILocation(...) etc.)."""
    toks = _tokenize(text)
    p.reset(toks, lineno)
    p.accept('distinct')
    if p.peek() == '!' and p.peek(1) == '{':
        p.i += 2
        return p.md_tuple_body()
    return text


# --------------------------------------------------------------------------- kernel metadata

_KIND_KEYS = {"air.buffer": "buffer", "air.indirect_buffer": "buffer",
              "air.threadgroup": "threadgroup", "air.texture": "texture",
              "air.sampler": "sampler"}
_BUILTINS = {
    "air.thread_position_in_grid", "air.thread_position_in_threadgroup",
    "air.threadgroup_position_in_grid", "air.threads_per_grid", "air.threads_per_threadgroup",
    "air.threadgroups_per_grid", "air.thread_index_in_threadgroup",
    "air.thread_index_in_simdgroup", "air.thread_index_in_quadgroup",
    "air.simdgroup_index_in_threadgroup", "air.quadgroup_index_in_threadgroup",
    "air.simdgroups_per_threadgroup", "air.quadgroups_per_threadgroup",
    "air.threads_per_simdgroup", "air.thread_execution_width",
    "air.dispatch_threads_per_threadgroup", "air.dispatch_simdgroups_per_threadgroup",
    "air.dispatch_quadgroups_per_threadgroup", "air.grid_origin", "air.grid_size",
    "air.stage_in_grid_origin", "air.stage_in_grid_size", "air.dispatch_threadgroups_per_grid",
}
_STR_VALUED = {"air.arg_type_name", "air.arg_name", "air.image_format"}


def _md_val(x):
    if isinstance(x, ConstInt):
        return x.value
    if isinstance(x, GlobalRef):
        return '@' + x.name
    if isinstance(x, MDRef):
        return f"!{int(x)}"
    return x


def _md_int(key: str, v) -> int:
    """The integer operand of kernel metadata `key`; anything else is malformed AIR."""
    if not isinstance(v, ConstInt):
        raise Unsupported(f"kernel metadata {key}: expected an integer, got {v!r}")
    return v.value


def _kernel_arg(items: list) -> KernelArg:
    idx = items[0].value if isinstance(items[0], ConstInt) else -1
    ka = KernelArg(index=idx, kind="other", raw=tuple(_md_val(x) for x in items))
    j = 1
    n = len(items)
    while j < n:
        key = items[j]
        j += 1
        if not isinstance(key, str):
            continue
        vals = []
        if key in _STR_VALUED:
            if j < n:
                vals.append(items[j])
                j += 1
        else:
            while j < n and not isinstance(items[j], str):
                vals.append(items[j])
                j += 1
        if ka.kind == "other":
            if key in _KIND_KEYS:
                ka.kind = _KIND_KEYS[key]
            elif key in _BUILTINS:
                ka.kind = "builtin"
                ka.builtin = key
        if key == "air.arg_name":
            ka.name = vals[0] if vals else ""
        elif key == "air.arg_type_name":
            ka.type_name = vals[0] if vals else ""
        elif key == "air.arg_type_size" and vals:
            ka.type_size = _md_int(key, vals[0])
        elif key == "air.arg_type_align_size" and vals:
            ka.align_size = _md_int(key, vals[0])
        elif key == "air.address_space" and vals:
            ka.address_space = _md_int(key, vals[0])
        elif key == "air.location_index" and vals:
            ka.location_index = _md_int(key, vals[0])
        elif key == "air.buffer_size" and vals:
            ka.buffer_size = _md_int(key, vals[0])
        elif key in ("air.read", "air.read_write", "air.write"):
            ka.access = key[4:]
        elif key == "air.arg_unused":
            ka.unused = True
        elif key in _BUILTINS and ka.builtin is None and ka.kind == "builtin":
            ka.builtin = key
    # Older AIR (e.g. 2.6, Metal 3.1) describes [[threadgroup(n)]] arguments as `air.buffer`
    # with address space 3; their slot is the threadgroup-memory index, not a buffer index.
    if ka.kind == "buffer" and ka.address_space == 3:
        ka.kind = "threadgroup"
    return ka


def _kernel_info(name: str, fn: Function | None, node: list, get) -> KernelInfo:
    """node = parsed kernel tuple [fnptr, !outputs, !args, !extra...]; get(MDRef) -> list."""
    args = []
    if len(node) > 2 and isinstance(node[2], MDRef):
        for a in get(node[2]):
            if isinstance(a, MDRef):
                a = get(a)
            if isinstance(a, list) and a:
                args.append(_kernel_arg(a))
    mwg = None
    for extra in node[3:]:
        if isinstance(extra, MDRef):
            extra = get(extra)
        if isinstance(extra, list) and extra and extra[0] == "air.max_work_group_size":
            mwg = _md_int(extra[0], extra[1] if len(extra) > 1 else None)
    if fn is not None:
        by_idx = {a.index: a for a in args}
        full = []
        for i in range(len(fn.params)):
            full.append(by_idx.get(i) or KernelArg(index=i, kind="other"))
        args = full
    return KernelInfo(name, args, mwg)


def _fill_module_md(mod: Module, named: dict, get, loaded_only: bool = False):
    """named: '!name' -> list of MDRef; get: MDRef -> parsed node. loaded_only: keep only the
    function constants whose global is in `mod` (load_kernel)."""
    for r in named.get("air.compile_options", []):
        n = get(r)
        if n and isinstance(n[0], str):
            mod.compile_options.append(n[0])
    for r in named.get("air.version", [])[:1]:
        mod.air_version = tuple(_md_val(x) for x in get(r))
    for r in named.get("air.language_version", [])[:1]:
        mod.language_version = tuple(_md_val(x) for x in get(r))
    for r in named.get("air.function_constants", []):
        n = get(r)
        if not n:
            continue
        g = n[0]
        e = {"global": g.name if isinstance(g, GlobalRef) else None,
             "type": n[1] if len(n) > 1 else None,
             "name": n[2] if len(n) > 2 else None,
             "index": n[3].value if len(n) > 3 and isinstance(n[3], ConstInt) else None}
        if not loaded_only or e["global"] in mod.globals:
            mod.function_constants.append(e)


# --------------------------------------------------------------------------- full parse

def parse_module(text: str, path: str = "") -> Module:
    """Parse a complete textual LLVM IR module."""
    lines = text.split('\n')
    mod = Module(source_path=path, text=text)
    ctx = _Ctx(path)
    p = _P(ctx)
    md_raw: dict = {}          # 'N' -> (text, lineno)
    named: dict = {}           # name -> list of MDRef
    # pass 1: named types (may be referenced before definition in principle)
    for ln, line in enumerate(lines, 1):
        if line[:1] == '%':
            name, st = _parse_type_def(p, line, ln)
            mod.types[name] = st
    ctx.types = mod.types
    nlines = len(lines)
    ln = 0
    while ln < nlines:
        line = lines[ln]
        ln += 1
        c = line[:1]
        if not c or c == ';' or c == '%':
            continue
        if c == '@':
            g = _parse_global(p, line, ln)
            mod.globals[g.name] = g
        elif line.startswith('define ') or line.startswith('declare '):
            f, num = _parse_fn_header(p, line, ln)
            if not f.is_decl:
                start = ln
                while ln < nlines and lines[ln] != '}':
                    ln += 1
                if ln >= nlines:
                    raise _unsup("unterminated function body", start, path)
                _parse_body(p, f, lines[start:ln], start + 1, num)
                ln += 1
            mod.functions[f.name] = f
        elif c == '!':
            m = re.match(r'!(\d+|[-A-Za-z$._0-9]+) = (.*)$', line)
            if m is None:
                raise _unsup(f"unrecognised metadata line: {line[:80]!r}", ln, path)
            key, rhs = m.group(1), m.group(2)
            mod.metadata['!' + key] = rhs
            if key.isdigit():
                md_raw[int(key)] = (rhs, ln)
            else:
                node = _parse_md_node(p, rhs, ln)
                named[key] = [x for x in node if isinstance(x, MDRef)] \
                    if isinstance(node, list) else []
        elif line.startswith('attributes #'):
            m = re.match(r'attributes (#\d+) = \{(.*)\}\s*$', line)
            if m is None:
                raise _unsup("malformed attribute group", ln, path)
            mod.attr_groups[m.group(1)] = m.group(2).strip()
        elif line.startswith('target datalayout') or line.startswith('target triple'):
            m = re.search(r'"(.*)"', line)
            if m is None:
                raise _unsup(f"unrecognised target line: {line[:80]!r}", ln, path)
            if line.startswith('target datalayout'):
                mod.datalayout = m.group(1)
            else:
                mod.triple = m.group(1)
        elif line.startswith('source_filename') or line.startswith('$'):
            continue
        elif line.startswith('module asm'):
            raise _unsup("module-level inline asm is not supported", ln, path)
        else:
            raise _unsup(f"unrecognised top-level line: {line[:80]!r}", ln, path)
    cache: dict = {}

    def get(r):
        r = int(r)
        if r not in cache:
            if r not in md_raw:
                raise _unsup(f"reference to undefined metadata !{r}", 0, path)
            txt, l2 = md_raw[r]
            cache[r] = _parse_md_node(p, txt, l2)
        return cache[r]

    _fill_module_md(mod, named, get)
    for r in named.get("air.kernel", []):
        node = get(r)
        if node and isinstance(node[0], GlobalRef):
            kname = node[0].name
            mod.kernels[kname] = _kernel_info(kname, mod.functions.get(kname), node, get)
    mod.static_inits = _static_inits(mod)
    return mod


def _ctor_globals(v) -> list:
    if isinstance(v, GlobalRef):
        return [v.name]
    if isinstance(v, ConstExpr):
        if v.op in ("getelementptr", "bitcast", "addrspacecast") and v.args:
            return _ctor_globals(v.args[0])
        if v.op == "select" and len(v.args) >= 3:
            return _ctor_globals(v.args[1]) + _ctor_globals(v.args[2])
    return []


def _static_inits(mod: Module) -> list:
    out = [f.name for f in mod.functions.values() if f.section == "air.static_init"]
    g = mod.globals.get("llvm.global_ctors")
    if g is not None and isinstance(g.init, ConstAgg):
        for e in g.init.elems:
            if isinstance(e, ConstAgg) and len(e.elems) >= 2:
                for nm in _ctor_globals(e.elems[1]):
                    if nm not in out:
                        out.append(nm)
    return out


# --------------------------------------------------------------------------- index

_INDEX_VERSION = 4


@dataclass
class FileIndex:
    path: str
    mtime_ns: int
    size: int
    version: int = _INDEX_VERSION
    source_filename: str = ""
    datalayout: str = ""
    triple: str = ""
    types: dict = field(default_factory=dict)        # name -> StructType (parsed)
    type_lines: dict = field(default_factory=dict)   # name -> line
    globals: dict = field(default_factory=dict)      # name -> (start, end, line)
    funcs: dict = field(default_factory=dict)        # name -> (start, end, line, is_decl)
    attr_groups: dict = field(default_factory=dict)  # '#N' -> raw text
    named_md: dict = field(default_factory=dict)     # name -> raw text
    md_first: int = 0
    md_offsets: array = field(default_factory=lambda: array('Q'))  # start of line !(first+k)
    md_end: int = 0
    md_line0: int = 0
    md_map: dict = field(default_factory=dict)       # id -> (offset, line) if non-contiguous
    kernels: dict = field(default_factory=dict)      # kernel name -> md node id
    static_inits: list = field(default_factory=list)


def _index_cache_file(path: str, st) -> Path:
    from airlean.air.compile import _repo_out
    h = hashlib.sha1(os.path.abspath(path).encode()).hexdigest()[:16]
    return _repo_out() / "cache" / "air_index" / f"{h}_{st.st_mtime_ns}_{st.st_size}.pkl"


_INDEX_MEMO: dict = {}
_NAME_RE = re.compile(rb'@("[^"]*"|[-A-Za-z$._0-9]+)')


def build_index(ll_path: str, use_cache: bool = True) -> FileIndex:
    ll_path = os.path.abspath(ll_path)
    st = os.stat(ll_path)
    key = (ll_path, st.st_mtime_ns, st.st_size)
    idx = _INDEX_MEMO.get(key)
    if idx is not None:
        return idx
    cf = _index_cache_file(ll_path, st)
    if use_cache and cf.exists():
        try:
            with open(cf, 'rb') as fh:
                idx = pickle.load(fh)
            if idx.version == _INDEX_VERSION:
                _INDEX_MEMO.clear()
                _INDEX_MEMO[key] = idx
                return idx
        except Exception:
            pass
    idx = _build_index(ll_path, st)
    if use_cache:
        cf.parent.mkdir(parents=True, exist_ok=True)
        for old in cf.parent.glob(cf.name.split('_')[0] + '_*.pkl'):
            try:
                old.unlink()
            except OSError:
                pass
        tmp = cf.with_suffix(f".tmp{os.getpid()}")
        with open(tmp, 'wb') as fh:
            pickle.dump(idx, fh, protocol=pickle.HIGHEST_PROTOCOL)
        os.replace(tmp, cf)
    _INDEX_MEMO.clear()
    _INDEX_MEMO[key] = idx
    return idx


def _build_index(path: str, st) -> FileIndex:
    with open(path, 'rb') as fh:
        data = fh.read()
    idx = FileIndex(path, st.st_mtime_ns, st.st_size)
    ctx = _Ctx(path)
    p = _P(ctx)
    n = len(data)

    def first_of(*pats, start=0):
        best = -1
        for pat in pats:
            k = data.find(pat, start)
            if k >= 0 and (best < 0 or k < best):
                best = k
        return best

    # ---- header (types, globals) up to the first function
    fstart = first_of(b'\ndefine ', b'\ndeclare ')
    fstart = n if fstart < 0 else fstart + 1
    pos, line = 0, 1
    type_text = {}
    while pos < fstart:
        e = data.find(b'\n', pos, fstart)
        if e < 0:
            e = fstart
        c = data[pos:pos + 1]
        if c == b'%':
            m = re.match(rb'%("[^"]*"|[-A-Za-z$._0-9]+) = ', data[pos:e])
            if m:
                type_text[_name('%' + m.group(1).decode())] = (data[pos:e].decode(), line)
        elif c == b'@':
            m = _NAME_RE.match(data, pos)
            idx.globals[_name('@' + m.group(1).decode())] = (pos, e, line)
        elif data.startswith(b'target datalayout', pos):
            idx.datalayout = re.search(rb'"(.*)"', data[pos:e]).group(1).decode()
        elif data.startswith(b'target triple', pos):
            idx.triple = re.search(rb'"(.*)"', data[pos:e]).group(1).decode()
        elif data.startswith(b'source_filename', pos):
            idx.source_filename = re.search(rb'"(.*)"', data[pos:e]).group(1).decode()
        pos = e + 1
        line += 1
    for name, (txt, ln) in type_text.items():
        ctx.types = idx.types
        nm, stp = _parse_type_def(p, txt, ln)
        idx.types[nm] = stp
        idx.type_lines[nm] = ln
    # ---- functions
    pos = fstart
    last_end = fstart
    static = []
    nd = data.find(b'\ndefine ', pos - 1)
    nc = data.find(b'\ndeclare ', pos - 1)
    while True:
        cands = [k for k in (nd, nc) if k >= 0]
        if not cands:
            break
        k = min(cands)
        s = k + 1
        line += data.count(b'\n', pos, s)
        he = data.find(b'\n', s)
        if he < 0:
            he = n
        m = _NAME_RE.search(data, s, he)
        fname = _name('@' + m.group(1).decode())
        if k == nd:
            e = data.find(b'\n}\n', he - 1)
            e = n if e < 0 else e + 2
            idx.funcs[fname] = (s, e, line, False)
            if b'section "air.static_init"' in data[m.end():he]:
                static.append(fname)
            nd = data.find(b'\ndefine ', e - 1)
            if nc >= 0 and nc < e:
                nc = data.find(b'\ndeclare ', e - 1)
        else:
            e = he
            idx.funcs[fname] = (s, e, line, True)
            nc = data.find(b'\ndeclare ', e)
        line += data.count(b'\n', s, e)
        pos = e
        last_end = e
    # ---- trailer: attributes, named metadata, numbered metadata
    pos = last_end
    if pos < n and data[pos:pos + 1] == b'\n':
        pos += 1
        line += 1
    offs = array('Q')
    md_first = None
    md_map = {}
    contiguous = True
    while pos < n:
        e = data.find(b'\n', pos)
        if e < 0:
            e = n
        c = data[pos:pos + 1]
        if c == b'!':
            if data[pos + 1:pos + 2].isdigit():
                mid = int(data[pos + 1:data.find(b' ', pos)])
                if md_first is None:
                    md_first = mid
                    idx.md_line0 = line
                if contiguous and mid != md_first + len(offs):
                    contiguous = False
                    md_map = {md_first + k: (o, 0) for k, o in enumerate(offs)}
                if contiguous:
                    offs.append(pos)
                else:
                    md_map[mid] = (pos, line)
            else:
                sp = data.find(b' = ', pos, e)
                idx.named_md[data[pos + 1:sp].decode()] = data[sp + 3:e].decode()
        elif data.startswith(b'attributes #', pos):
            m = re.match(rb'attributes (#\d+) = \{(.*)\}\s*$', data[pos:e])
            if m:
                idx.attr_groups[m.group(1).decode()] = m.group(2).decode().strip()
        pos = e + 1
        line += 1
    idx.md_first = md_first or 0
    idx.md_offsets = offs
    idx.md_map = md_map
    idx.md_end = n
    # ---- kernels
    kl = idx.named_md.get("air.kernel")
    if kl:
        for r in re.findall(r'!(\d+)', kl):
            txt = _md_text(data, idx, int(r))
            m = re.search(r'@("[^"]*"|[-A-Za-z$._0-9]+)', txt)
            if m:
                idx.kernels[_name('@' + m.group(1))] = int(r)
    # ---- static initialisers
    if "llvm.global_ctors" in idx.globals:
        s, e, _ = idx.globals["llvm.global_ctors"]
        for m in re.finditer(r'@("[^"]*"|[-A-Za-z$._0-9]+)', data[s:e].decode()):
            nm = _name('@' + m.group(1))
            if nm in idx.funcs and nm not in static:
                static.append(nm)
    idx.static_inits = static
    return idx


def _md_text(data, idx: FileIndex, r: int) -> str:
    if idx.md_map:
        if r not in idx.md_map:
            raise KeyError(f"metadata !{r} not found")
        s = idx.md_map[r][0]
    else:
        k = r - idx.md_first
        if not 0 <= k < len(idx.md_offsets):
            raise KeyError(f"metadata !{r} not found")
        s = idx.md_offsets[k]
    e = data.find(b'\n', s)
    if e < 0:
        e = len(data)
    raw = bytes(data[s:e]).decode()
    pre = f"!{r} = "
    if not raw.startswith(pre):
        raise KeyError(f"metadata numbering is not contiguous at !{r}")
    return raw[len(pre):].rstrip()


def list_kernels(ll_path: str) -> list:
    return list(build_index(ll_path).kernels)


# --------------------------------------------------------------------------- per-kernel load

def load_kernel(ll_path: str, kernel: str, use_cache: bool = True) -> Module:
    """Parse only `kernel` (and everything it transitively needs) from a large .ll file.
    `use_cache=False`: no index file under out/cache (for short-lived files)."""
    idx = build_index(ll_path, use_cache)
    if kernel not in idx.kernels:
        raise KeyError(f"{kernel!r} is not a kernel in {ll_path}")
    path = idx.path
    with open(path, 'rb') as fh:
        mm = mmap.mmap(fh.fileno(), 0, access=mmap.ACCESS_READ)
        try:
            return _load(idx, mm, kernel, path)
        finally:
            mm.close()


def _load(idx: FileIndex, mm, kernel: str, path: str) -> Module:
    ctx = _Ctx(path, idx.types)
    p = _P(ctx)
    mod = Module(source_path=path, triple=idx.triple, datalayout=idx.datalayout)
    md_cache: dict = {}

    def get(r):
        r = int(r)
        node = md_cache.get(r)
        if node is None:
            txt = _md_text(mm, idx, r)
            mod.metadata[f"!{r}"] = txt
            mline = idx.md_map[r][1] if idx.md_map else idx.md_line0 + r - idx.md_first
            node = md_cache[r] = _parse_md_node(p, txt, mline)
        return node

    # kernel metadata first: it can reference globals (implicit function-constant predicates)
    knode = get(idx.kernels[kernel])
    if len(knode) > 2 and isinstance(knode[2], MDRef):
        for a in get(knode[2]):
            if isinstance(a, MDRef):
                for x in get(a):
                    if isinstance(x, MDRef):
                        get(x)
    for extra in knode[3:]:
        if isinstance(extra, MDRef):
            get(extra)
    todo = [kernel] + [s for s in idx.static_inits if s != kernel]
    if idx.static_inits and "llvm.global_ctors" in idx.globals:
        todo.append("llvm.global_ctors")
    todo.extend(n for n in ctx.grefs if n != kernel)
    ctx.grefs.clear()
    seen = set()
    while todo:
        name = todo.pop()
        if name in seen:
            continue
        seen.add(name)
        fe = idx.funcs.get(name)
        if fe is not None:
            s, e, ln, is_decl = fe
            text = mm[s:e].decode()
            lines = text.split('\n')
            f, num = _parse_fn_header(p, lines[0], ln)
            if not is_decl:
                if lines[-1] != '}':
                    raise _unsup("unterminated function body", ln, path)
                _parse_body(p, f, lines[1:-1], ln + 1, num)
            mod.functions[name] = f
        else:
            ge = idx.globals.get(name)
            if ge is None:
                raise _unsup(f"reference to undefined global @{name}", 0, path)
            s, e, ln = ge
            g = _parse_global(p, mm[s:e].decode(), ln)
            mod.globals[name] = g
        if ctx.grefs:
            todo.extend(x for x in ctx.grefs if x not in seen)
            ctx.grefs.clear()
    # named types: transitive closure
    tq = list(ctx.trefs)
    while tq:
        tn = tq.pop()
        if tn in mod.types:
            continue
        st = idx.types.get(tn)
        if st is None:
            raise _unsup(f"reference to undefined type %{tn}", 0, path)
        mod.types[tn] = st
        stack = list(st.fields)
        while stack:
            t = stack.pop()
            if isinstance(t, NamedTypeRef):
                tq.append(t.name)
            elif isinstance(t, (PtrType,)):
                stack.append(t.pointee)
            elif isinstance(t, (ArrType, VecType)):
                stack.append(t.elem)
            elif isinstance(t, StructType):
                stack.extend(t.fields)
            elif isinstance(t, FuncType):
                stack.append(t.ret)
                stack.extend(t.params)
    for a in sorted(ctx.arefs):
        if a in idx.attr_groups:
            mod.attr_groups[a] = idx.attr_groups[a]
    # module-level metadata
    named = {}
    for key in ("air.compile_options", "air.version", "air.language_version",
                "air.function_constants"):
        txt = idx.named_md.get(key)
        if txt is not None:
            mod.metadata['!' + key] = txt
            named[key] = [MDRef(int(x)) for x in re.findall(r'!(\d+)', txt)]
    _fill_module_md(mod, named, get, loaded_only=True)
    mod.kernels[kernel] = _kernel_info(kernel, mod.functions[kernel], knode, get)
    mod.static_inits = [s for s in idx.static_inits if s in mod.functions]
    return mod
