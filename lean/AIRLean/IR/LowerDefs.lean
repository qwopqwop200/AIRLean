import AIRLean.IR.Syntax

/-!
# Core AIR Canonicalization, Intrinsic Classification, and Lowering (Runtime Definitions)

Runtime-safe definitions shared across `Sem/`, `Symb/`, `Prove/`, `Overflow/`, and `Check/`:
* `IntrinsicKind` and `classifyIntrinsic`: single canonical classifier for `llvm.*` and `air.*`
  intrinsics, replacing duplicated `splitOn "."` string matching across passes.
* `ConvertSpec`, `parseConvert`, `ctype`, `fkindOfTok`, `tokBits`, `stripPrec`, `parseCastOp?`:
  shared AIR type-token and conversion parsers.
* `canonICmp` / `canonFCmp`: bit-exact comparison canonicalization (`ugt`/`uge`/`sgt`/`sge` ->
  `ult`/`ule`/`slt`/`sle` and `ogt`/`oge`/`ugt`/`uge` -> `olt`/`ole`/`ult`/`ule` via operand swap).
* `lowerCastOp`: sound identity-cast elision for same-type `bitcast` / `addrspacecast`.
* `lowerInstr` / `lowerBlock` / `lowerFn` / `lowerModule`: pure core AIR canonicalization and
  lowering of `llvm.dbg.*`, `llvm.expect.*`, and scalar integer `smin`/`smax`/`umin`/`umax`/
  `abs`/`clamp` intrinsics into core `icmp` + `select` + `sub` instructions.

Imports ONLY `AIRLean.IR.Syntax` so `AirleanBin` stays lightweight. Semantics-preservation proofs
live in `AIRLean.IR.Lower` (proof-only; never imported by `AirleanBin`).
-/

namespace AIRLean.IR.Lower
open AIRLean.IR

/-! ## Shared AIR type-token and cast helpers -/

/-- Strip a leading vector prefix (`v<digits>`) from an AIR type token (e.g. `v4f32` -> `f32`). -/
def ctype (tok : String) : String :=
  (tok.dropWhile fun c => c == 'v' || c.isDigit).toString

/-- Parse an AIR float token (scalar or vector lane, e.g. `f32`, `v4f16`, `bf16`) to `FKind`. -/
def fkindOfTok (tok : String) : Option FKind :=
  match ctype tok with
  | "f32" => some .float
  | "f16" => some .half
  | "bf16" => some .bfloat
  | "f64" => some .double
  | _ => none

/-- Parse the bit width of an AIR integer token (e.g. `i32`, `v4i16` -> `some 32`, `some 16`). -/
def tokBits (tok : String) : Option Nat :=
  let s := ctype tok
  if s.startsWith "i" then (s.drop 1).toString.toNat? else none

/-- Strip a leading `fast_` or `precise_` precision prefix from an AIR intrinsic family name. -/
def stripPrec (fam : String) : String :=
  ((fam.dropPrefix? "fast_").map (·.toString)).getD
    (((fam.dropPrefix? "precise_").map (·.toString)).getD fam)

/-- Parse an LLVM cast opcode string into `CastOp`. -/
def parseCastOp? (s : String) : Option CastOp :=
  castop? s

/-- Parsed specification of `air.convert[.sat].<dk>.<dt>.<sk>.<st>`. -/
structure ConvertSpec where
  sat : Bool
  dk : String
  dt : String
  sk : String
  st : String
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Parse the tokens after `"air" :: "convert" :: rest` into a `ConvertSpec`. -/
def parseConvert : List String → Option ConvertSpec
  | ["sat", dk, dt, sk, st] => some { sat := true, dk, dt, sk, st }
  | [dk, dt, sk, st] => if dk == "sat" then none else some { sat := false, dk, dt, sk, st }
  | _ => none

/-! ## Canonical Intrinsic Classification -/

inductive MemIntrKind where
  | memcpy | memmove | memset
  deriving Repr, BEq, DecidableEq, Inhabited

def MemIntrKind.llvmName : MemIntrKind → String
  | .memcpy => "memcpy"
  | .memmove => "memmove"
  | .memset => "memset"

inductive IntUnIntr where
  | popcount | clz | ctz | bitreverse | bswap
  | abs (signed : Bool := true) (isLlvm : Bool := false)
  deriving Repr, BEq, DecidableEq, Inhabited

inductive IntBinIntr where
  | smin | smax | umin | umax
  | absdiff (signed : Bool := true)
  | haddS | haddU | rhaddS | rhaddU
  | addSatS | addSatU | subSatS | subSatU
  | mulHiS | mulHiU | mul24S | mul24U | rotate
  deriving Repr, BEq, DecidableEq, Inhabited

inductive IntTerIntr where
  | clampS | clampU | min3S | min3U | max3S | max3U | median3S | median3U
  | madHiS | madHiU | mad24S | mad24U | madSatS | madSatU | fshl | fshr
  deriving Repr, BEq, DecidableEq, Inhabited

inductive IntrinsicKind where
  | nop
  | lifetime (isStart : Bool)
  | memOp (kind : MemIntrKind)
  | intUn (op : IntUnIntr)
  | intBin (op : IntBinIntr)
  | intTer (op : IntTerIntr)
  | intWithOvf (op : BinOp) (signed : Bool)
  | expect
  | convert (spec : ConvertSpec)
  | vecReduce (op : String)
  | boolVecReduce (isAny : Bool)
  | simdMatrix8x8 (op : String)
  | builtinGetter (fam : String)
  | frexp
  | sincos
  | dot
  | llvmPowi
  | llvmFlt (base : String)
  | airFlt (fam : String)
  | other (name : String)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Program-scope AIR built-in getter families (`air.get_*`, `air.is_uniform`,
`air.normalize_function_constant_predicate`, and SIMD-group built-in getters). -/
def isBuiltinGetterFam (fam : String) : Bool :=
  fam ∈ ["get_global_id", "get_local_id", "get_group_id", "get_local_size",
         "get_dispatch_local_size", "get_global_size", "get_num_groups",
         "get_local_linear_id", "get_simdgroup_index_in_threadgroup",
         "get_simdgroups_per_threadgroup", "get_dispatch_simdgroups_per_threadgroup",
         "get_thread_index_in_quadgroup", "get_quadgroup_index_in_threadgroup",
         "get_quadgroups_per_threadgroup", "get_dispatch_quadgroups_per_threadgroup",
         "get_simdgroup_size", "get_threads_per_simdgroup", "get_thread_index_in_simdgroup",
         "is_uniform", "normalize_function_constant_predicate"]

/-- LLVM floating-point intrinsic base names modelled by `Sem.Float.llvmFloat`. -/
def isLlvmFloatBase (b : String) : Bool :=
  b ∈ ["fma", "fmuladd", "minnum", "maxnum", "minimum", "maximum", "fabs", "copysign", "sqrt",
       "floor", "ceil", "trunc", "rint", "round", "nearbyint", "roundeven",
       "exp", "exp2", "log", "log2", "log10", "sin", "cos", "pow"]

/-- AIR floating-point intrinsic base names (after `stripPrec`) modelled by `Sem.Float.airFloat`. -/
def isAirFloatBase (nm : String) : Bool :=
  nm ∈ ["fmax", "fmin", "fabs", "copysign", "round", "fmod", "floor", "ceil", "trunc", "rint",
        "sqrt", "rsqrt", "sign", "fdim", "fract", "fma", "nextafter", "divide", "ldexp",
        "fmax3", "fmin3", "fmedian3", "saturate", "clamp", "step", "mix",
        "exp", "exp2", "exp10", "log", "log2", "log10", "sin", "cos", "tan",
        "asin", "acos", "atan", "sinh", "cosh", "tanh", "asinh", "acosh", "atanh",
        "sinpi", "cospi", "tanpi", "pow", "powr", "atan2"]

/-- Classify the tokens after `"llvm" :: rest`. -/
def classifyLlvm (name : String) : List String → IntrinsicKind
  | "dbg" :: _ => .nop
  | "assume" :: _ => .nop
  | "experimental" :: "noalias" :: "scope" :: "decl" :: _ => .nop
  | "invariant" :: _ => .nop
  | "lifetime" :: "start" :: _ => .lifetime true
  | "lifetime" :: "end" :: _ => .lifetime false
  | "memcpy" :: _ => .memOp .memcpy
  | "memmove" :: _ => .memOp .memmove
  | "memset" :: _ => .memOp .memset
  | "expect" :: _ => .expect
  | "powi" :: _ => .llvmPowi
  | "vector" :: "reduce" :: r => .vecReduce (r.headD "")
  | "smin" :: _ => .intBin .smin
  | "smax" :: _ => .intBin .smax
  | "umin" :: _ => .intBin .umin
  | "umax" :: _ => .intBin .umax
  | "ctpop" :: _ => .intUn .popcount
  | "ctlz" :: _ => .intUn .clz
  | "cttz" :: _ => .intUn .ctz
  | "bitreverse" :: _ => .intUn .bitreverse
  | "bswap" :: _ => .intUn .bswap
  | "abs" :: _ => .intUn (.abs true true)
  | "fshl" :: _ => .intTer .fshl
  | "fshr" :: _ => .intTer .fshr
  | "sadd" :: "with" :: "overflow" :: _ => .intWithOvf .add true
  | "uadd" :: "with" :: "overflow" :: _ => .intWithOvf .add false
  | "ssub" :: "with" :: "overflow" :: _ => .intWithOvf .sub true
  | "usub" :: "with" :: "overflow" :: _ => .intWithOvf .sub false
  | "smul" :: "with" :: "overflow" :: _ => .intWithOvf .mul true
  | "umul" :: "with" :: "overflow" :: _ => .intWithOvf .mul false
  | "sadd" :: "sat" :: _ => .intBin .addSatS
  | "uadd" :: "sat" :: _ => .intBin .addSatU
  | "ssub" :: "sat" :: _ => .intBin .subSatS
  | "usub" :: "sat" :: _ => .intBin .subSatU
  | b :: _ => if isLlvmFloatBase b then .llvmFlt b else .other name
  | [] => .other name

/-- Classify the tokens after `"air" :: rest`. -/
def classifyAir (name : String) : List String → IntrinsicKind
  | "convert" :: rest =>
    match parseConvert rest with
    | some spec => .convert spec
    | none => .other name
  | "any" :: _ => .boolVecReduce true
  | "all" :: _ => .boolVecReduce false
  | "frexp" :: _ => .frexp
  | "sincos" :: _ | "fast_sincos" :: _ | "precise_sincos" :: _ => .sincos
  | "dot" :: _ => .dot
  | "popcount" :: _ => .intUn .popcount
  | "clz" :: _ => .intUn .clz
  | "ctz" :: _ => .intUn .ctz
  | "reverse_bits" :: _ => .intUn .bitreverse
  | "rotate" :: _ => .intBin .rotate
  | "min" :: rest => .intBin (if rest.dropLast.contains "s" then .smin else .umin)
  | "max" :: rest => .intBin (if rest.dropLast.contains "s" then .smax else .umax)
  | "abs" :: rest => .intUn (.abs (rest.dropLast.contains "s") false)
  | "abs_diff" :: rest => .intBin (.absdiff (rest.dropLast.contains "s"))
  | "hadd" :: rest => .intBin (if rest.dropLast.contains "s" then .haddS else .haddU)
  | "rhadd" :: rest => .intBin (if rest.dropLast.contains "s" then .rhaddS else .rhaddU)
  | "add_sat" :: rest => .intBin (if rest.dropLast.contains "s" then .addSatS else .addSatU)
  | "sub_sat" :: rest => .intBin (if rest.dropLast.contains "s" then .subSatS else .subSatU)
  | "mul_hi" :: rest => .intBin (if rest.dropLast.contains "s" then .mulHiS else .mulHiU)
  | "mul24" :: rest => .intBin (if rest.dropLast.contains "s" then .mul24S else .mul24U)
  | "clamp" :: rest =>
    let p := rest.dropLast
    if p.contains "s" then .intTer .clampS
    else if p.contains "u" then .intTer .clampU
    else .airFlt "clamp"
  | "min3" :: rest => .intTer (if rest.dropLast.contains "s" then .min3S else .min3U)
  | "max3" :: rest => .intTer (if rest.dropLast.contains "s" then .max3S else .max3U)
  | "median3" :: rest => .intTer (if rest.dropLast.contains "s" then .median3S else .median3U)
  | "mad_hi" :: rest => .intTer (if rest.dropLast.contains "s" then .madHiS else .madHiU)
  | "mad24" :: rest => .intTer (if rest.dropLast.contains "s" then .mad24S else .mad24U)
  | "mad_sat" :: rest => .intTer (if rest.dropLast.contains "s" then .madSatS else .madSatU)
  | fam :: _ =>
    if fam.startsWith "simdgroup_matrix_8x8_" then
      .simdMatrix8x8 ((fam.drop 21).toString)
    else if isBuiltinGetterFam fam then
      .builtinGetter fam
    else if isAirFloatBase (stripPrec fam) then
      .airFlt fam
    else
      .other name
  | [] => .other name

/-- Classify any AIR or LLVM intrinsic name into a canonical `IntrinsicKind`. -/
def classifyIntrinsic (name : String) : IntrinsicKind :=
  match name.splitOn "." with
  | "llvm" :: rest => classifyLlvm name rest
  | "air" :: rest => classifyAir name rest
  | _ => if name.startsWith "___metal_frexp_" then .frexp else .other name

/-- Whether `name` is a pure no-op metadata/annotation intrinsic (`llvm.dbg.*`, `llvm.assume*`,
`llvm.experimental.noalias.scope.decl`, `llvm.invariant.*`). -/
def isNopIntrinsic (name : String) : Bool :=
  match classifyIntrinsic name with
  | .nop => true
  | _ => false

/-- Whether `name` is specifically a debug-info intrinsic (`llvm.dbg.*`), safe to drop without
removing `llvm.assume` path assumptions. -/
def isDbgIntrinsic (name : String) : Bool :=
  match name.splitOn "." with
  | "llvm" :: "dbg" :: _ => true
  | _ => false

/-! ## Pure Core AIR Canonicalization & Lowering -/

/-- Polymorphic canonicalization of an `ICmp` predicate and its two operands: rewrites
`ugt`/`uge`/`sgt`/`sge` into `ult`/`ule`/`slt`/`sle` by swapping operands. -/
def canonICmpPair {α : Type} (p : ICmp) (a b : α) : ICmp × α × α :=
  match p with
  | .ugt => (.ult, b, a)
  | .uge => (.ule, b, a)
  | .sgt => (.slt, b, a)
  | .sge => (.sle, b, a)
  | p => (p, a, b)

/-- Canonicalize an `ICmp` predicate and its IR operands. -/
def canonICmp (p : ICmp) (a b : Value) : ICmp × Value × Value :=
  canonICmpPair p a b

/-- Polymorphic canonicalization of an `FCmp` predicate and its two operands: rewrites
`ogt`/`oge`/`ugt`/`uge` into `olt`/`ole`/`ult`/`ule` by swapping operands (bit-exact on NaN,
infinities, subnormals, and signed zeros). -/
def canonFCmpPair {α : Type} (p : FCmp) (a b : α) : FCmp × α × α :=
  match p with
  | .ogt => (.olt, b, a)
  | .oge => (.ole, b, a)
  | .ugt => (.ult, b, a)
  | .uge => (.ule, b, a)
  | p => (p, a, b)

/-- Canonicalize an `FCmp` predicate and its IR operands. -/
def canonFCmp (p : FCmp) (a b : Value) : FCmp × Value × Value :=
  canonFCmpPair p a b

/-- Sound identity-cast elision: returns `some v` when `cast op v : src -> dst` is guaranteed to
preserve `v` identically (`bitcast` or `addrspacecast` with `src == dst`). -/
def lowerCastOp (op : CastOp) (v : Value) (src dst : Ty) : Option Value :=
  if src == dst then
    match op with
    | .bitcast | .addrspacecast => some v
    | _ => none
  else none

/-- The syntactic `Ty` attached to a `Value`. -/
def valueTy : Value → Ty
  | .local _ t | .global _ t | .int t _ | .float t _ | .null t | .undef t
  | .poison t | .zero t | .agg t _ | .cexpr t _ => t
  | .md _ => .metadata

private def okScalarIntW (w : Nat) : Bool := 0 < w && w ≤ 64

private def mkHelper (base : Instr) (res : String) (ty : Ty) (op : Op)
    (flags : Flags := []) : Instr :=
  { res := some res, ty, op, flags, md := base.md, line := base.line }

private def mkFinal (base : Instr) (op : Op) (flags : Flags := []) : Instr :=
  { base with op, flags }

/-- Lower a single IR instruction into one or more canonical core AIR instructions:
* canonicalizes `icmp` / `fcmp` predicates;
* drops void `llvm.dbg.*` calls (never dropping side-effecting, memory, lifetime, or barrier calls);
* lowers `llvm.expect.*` `(v, _)` to `select i1 1, v, v`;
* lowers scalar `1..64`-bit `smin`/`smax`/`umin`/`umax`/`abs`/`clamp` calls into canonical
  `icmp` + `select` + `sub` instructions using deterministic SSA names derived from `ins.res`. -/
def lowerInstr (ins : Instr) : List Instr :=
  match ins.op with
  | .icmp p a b =>
    let (p', a', b') := canonICmp p a b
    [{ ins with op := .icmp p' a' b' }]
  | .fcmp p a b =>
    let (p', a', b') := canonFCmp p a b
    [{ ins with op := .fcmp p' a' b' }]
  | .call callee _ args _ =>
    if ins.res.isNone && isDbgIntrinsic callee then
      []
    else
      match ins.res, classifyIntrinsic callee with
      | some _, .expect =>
        match args with
        | v :: _ => [mkFinal ins (.select (.int (.int 1) 1) v v)]
        | _ => [ins]
      | some r, .intBin op =>
        match ins.ty, args with
        | .int w, [a, b] =>
          if okScalarIntW w && valueTy a == .int w && valueTy b == .int w then
            let cname := s!"__airlean_lower_{r}_cmp"
            let cval := Value.local cname (.int 1)
            match op with
            | .smin =>
              [mkHelper ins cname (.int 1) (.icmp .slt a b),
               mkFinal ins (.select cval a b)]
            | .smax =>
              [mkHelper ins cname (.int 1) (.icmp .slt a b),
               mkFinal ins (.select cval b a)]
            | .umin =>
              [mkHelper ins cname (.int 1) (.icmp .ult a b),
               mkFinal ins (.select cval a b)]
            | .umax =>
              [mkHelper ins cname (.int 1) (.icmp .ult a b),
               mkFinal ins (.select cval b a)]
            | _ => [ins]
          else [ins]
        | _, _ => [ins]
      | some r, .intUn (.abs signed isLlvm) =>
        match ins.ty with
        | .int w =>
          if okScalarIntW w then
            let zero := Value.int (.int w) 0
            let cname := s!"__airlean_lower_{r}_cmp"
            let nname := s!"__airlean_lower_{r}_neg"
            let cval := Value.local cname (.int 1)
            let nval := Value.local nname (.int w)
            if isLlvm then
              match args with
              | [x, .int (.int 1) flag] =>
                if valueTy x == .int w && (flag == 0 || flag == 1) then
                  let fl : Flags := if flag == 1 then ["nsw"] else []
                  [mkHelper ins cname (.int 1) (.icmp .slt x zero),
                   mkHelper ins nname (.int w) (.bin .sub zero x) fl,
                   mkFinal ins (.select cval nval x)]
                else [ins]
              | _ => [ins]
            else
              match args with
              | [x] =>
                if valueTy x == .int w then
                  if signed then
                    [mkHelper ins cname (.int 1) (.icmp .slt x zero),
                     mkHelper ins nname (.int w) (.bin .sub zero x),
                     mkFinal ins (.select cval nval x)]
                  else
                    [mkFinal ins (.select (.int (.int 1) 1) x x)]
                else [ins]
              | _ => [ins]
          else [ins]
        | _ => [ins]
      | some r, .intTer op =>
        match op, ins.ty, args with
        | .clampS, .int w, [x, lo, hi] | .clampU, .int w, [x, lo, hi] =>
          if okScalarIntW w && valueTy x == .int w &&
              valueTy lo == .int w && valueTy hi == .int w then
            let pred : ICmp := if op == .clampS then .slt else .ult
            let c1 := s!"__airlean_lower_{r}_cmp1"
            let m1 := s!"__airlean_lower_{r}_max"
            let c2 := s!"__airlean_lower_{r}_cmp2"
            let c1v := Value.local c1 (.int 1)
            let m1v := Value.local m1 (.int w)
            let c2v := Value.local c2 (.int 1)
            [mkHelper ins c1 (.int 1) (.icmp pred x lo),
             mkHelper ins m1 (.int w) (.select c1v lo x),
             mkHelper ins c2 (.int 1) (.icmp pred m1v hi),
             mkFinal ins (.select c2v m1v hi)]
          else [ins]
        | _, _, _ => [ins]
      | _, _ => [ins]
  | _ => [ins]

/-- Lower all instructions in a basic block while preserving its label. -/
def lowerBlock (b : Block) : Block :=
  { b with instrs := (b.instrs.toList.flatMap lowerInstr).toArray }

/-- Lower all basic blocks of a function while preserving its signature and block count. -/
def lowerFn (f : Function) : Function :=
  { f with blocks := f.blocks.map lowerBlock }

/-- Lower all functions in a module while preserving types, globals, and kernel metadata. -/
def lowerModule (m : Module) : Module :=
  { m with functions := m.functions.map lowerFn }

end AIRLean.IR.Lower
