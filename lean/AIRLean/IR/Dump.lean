import AIRLean.IR.Syntax

/-!
# Canonical text of an AIR module
-/

namespace AIRLean.IR.Dump
open AIRLean.IR

/-- A name or string: plain when `[-A-Za-z$._0-9]+`, else quoted with `\XX` escapes. -/
def q (s : String) : String :=
  let plain (c : Char) := c.isAlphanum || c == '-' || c == '$' || c == '.' || c == '_'
  if !s.isEmpty && s.all plain then s
  else
    let d := "0123456789ABCDEF".toList
    "\"" ++ s.foldl (fun acc c =>
      let n := c.toNat
      if n < 0x20 || c == '"' || c == '\\' || (0x7F ≤ n && n ≤ 0xFF) then
        acc ++ "\\" ++ String.ofList [d.getD (n / 16) '0', d.getD (n % 16) '0']
      else acc.push c) "" ++ "\""

/-- The type of a value (`metadata` for a metadata operand). -/
def valTy : Value → Ty
  | .local _ t | .global _ t | .int t _ | .float t _ | .null t | .undef t | .poison t
  | .zero t | .agg t _ | .cexpr t _ => t
  | .md _ => .metadata

def fkind : FKind → String
  | .half => "half" | .bfloat => "bfloat" | .float => "float" | .double => "double"

def tyAux (fuel : Nat) (t : Ty) : String :=
  match fuel with
  | 0 => "..."
  | fuel + 1 =>
    match t with
    | .int b => s!"i{b}"
    | .float k => fkind k
    | .void => "void" | .label => "label" | .metadata => "metadata"
    | .ptr p a => tyAux fuel p ++ (if a == 0 then "" else s!" addrspace({a})") ++ "*"
    | .vec n e => s!"<{n} x {tyAux fuel e}>"
    | .arr n e => s!"[{n} x {tyAux fuel e}]"
    | .struct fs packed =>
      let body := if fs.isEmpty then "{}" else "{ " ++ ", ".intercalate (fs.map (tyAux fuel)) ++ " }"
      if packed then "<" ++ body ++ ">" else body
    | .named n => "%" ++ q n
    | .func r ps va =>
      tyAux fuel r ++ " (" ++ ", ".intercalate (ps.map (tyAux fuel) ++ if va then ["..."] else []) ++ ")"

def ty (t : Ty) : String := tyAux 10000 t
def hexU (n : Nat) : String := (String.ofList (Nat.toDigits 16 n)).toUpper

def binop : BinOp → String
  | .add => "add" | .sub => "sub" | .mul => "mul" | .sdiv => "sdiv" | .udiv => "udiv"
  | .srem => "srem" | .urem => "urem" | .shl => "shl" | .lshr => "lshr" | .ashr => "ashr"
  | .and => "and" | .or => "or" | .xor => "xor" | .fadd => "fadd" | .fsub => "fsub"
  | .fmul => "fmul" | .fdiv => "fdiv" | .frem => "frem"

def icmp : ICmp → String
  | .eq => "eq" | .ne => "ne" | .ugt => "ugt" | .uge => "uge" | .ult => "ult" | .ule => "ule"
  | .sgt => "sgt" | .sge => "sge" | .slt => "slt" | .sle => "sle"

def fcmp : FCmp → String
  | .false => "false" | .oeq => "oeq" | .ogt => "ogt" | .oge => "oge" | .olt => "olt"
  | .ole => "ole" | .one => "one" | .ord => "ord" | .ueq => "ueq" | .ugt => "ugt"
  | .uge => "uge" | .ult => "ult" | .ule => "ule" | .une => "une" | .uno => "uno" | .true => "true"

def castop : CastOp → String
  | .zext => "zext" | .sext => "sext" | .trunc => "trunc" | .fpext => "fpext"
  | .fptrunc => "fptrunc" | .bitcast => "bitcast" | .addrspacecast => "addrspacecast"
  | .fptosi => "fptosi" | .fptoui => "fptoui" | .sitofp => "sitofp" | .uitofp => "uitofp"
  | .ptrtoint => "ptrtoint" | .inttoptr => "inttoptr"

def rmw : RmwOp → String
  | .xchg => "xchg" | .add => "add" | .sub => "sub" | .and => "and" | .nand => "nand"
  | .or => "or" | .xor => "xor" | .max => "max" | .min => "min" | .umax => "umax"
  | .umin => "umin" | .fadd => "fadd" | .fsub => "fsub" | .fmax => "fmax" | .fmin => "fmin"

def ordering : Ordering → String
  | .notatomic => "notatomic" | .unordered => "unordered" | .monotonic => "monotonic"
  | .acquire => "acquire" | .release => "release" | .acq_rel => "acq_rel" | .seq_cst => "seq_cst"

/-- Sorted, without repeats, each preceded by a space. -/
def flags (fl : Flags) : String :=
  String.join ((fl.toArray.qsort (· < ·)).toList.eraseDups.map (" " ++ ·))

mutual
private def valueAux (fuel : Nat) (v : Value) : String :=
  match fuel with
  | 0 => "..."
  | fuel + 1 =>
    match v with
    | .local n t => ty t ++ " %" ++ q n
    | .global n t => ty t ++ " @" ++ q n
    | .int t v => ty t ++ " " ++ toString v
    | .float t b => ty t ++ " 0x" ++ hexU b
    | .null t => ty t ++ " null" | .undef t => ty t ++ " undef"
    | .poison t => ty t ++ " poison" | .zero t => ty t ++ " zeroinitializer"
    | .agg t es => ty t ++ " [" ++ ", ".intercalate (es.map (valueAux fuel)) ++ "]"
    | .cexpr t e => ty t ++ " (" ++ cexprAux fuel e ++ ")"
    | .md s => "metadata " ++ q s

private def cexprAux (fuel : Nat) (e : ConstExpr) : String :=
  match fuel with
  | 0 => "..."
  | fuel + 1 =>
    let vs (xs : List Value) := ", ".intercalate (xs.map (valueAux fuel))
    match e with
    | .gep src inb base idx => "getelementptr" ++ (if inb then " inbounds" else "") ++ " " ++ ty src ++ ", " ++ vs (base :: idx)
    | .cast op v => op ++ " " ++ valueAux fuel v
    | .bin op fl a b => binop op ++ flags fl ++ " " ++ vs [a, b]
    | .icmp p a b => "icmp " ++ icmp p ++ " " ++ vs [a, b]
    | .fcmp p a b => "fcmp " ++ fcmp p ++ " " ++ vs [a, b]
    | .select c a b => "select " ++ vs [c, a, b]
end

def value (v : Value) : String := valueAux 10000 v
def vals (vs : List Value) : String := ", ".intercalate (vs.map value)
def optNat (o : Option Nat) : String := (o.map toString).getD "none"
def lab (l : String) : String := "%" ++ q l
def strs (l : List String) : String := "[" ++ " ".intercalate (l.map q) ++ "]"
def optStr (o : Option String) : String := (o.map q).getD "none"

/-- The op name and operands of an instruction. -/
def op : Op → String × String
  | .bin o a b => (binop o, vals [a, b])
  | .fneg a => ("fneg", value a) | .freeze a => ("freeze", value a)
  | .icmp p a b => ("icmp", icmp p ++ " " ++ vals [a, b])
  | .fcmp p a b => ("fcmp", fcmp p ++ " " ++ vals [a, b])
  | .select c a b => ("select", vals [c, a, b])
  | .cast o v _ => (castop o, value v)
  | .phi inc => ("phi", ", ".intercalate (inc.map fun (v, l) => "[" ++ value v ++ ", " ++ lab l ++ "]"))
  | .gep src base idx => ("getelementptr", ty src ++ ", " ++ vals (base :: idx))
  | .load _ p al => ("load", value p ++ " align " ++ optNat al)
  | .store v p al => ("store", vals [v, p] ++ " align " ++ optNat al)
  | .alloca t n al => ("alloca", ty t ++ (n.map (", " ++ value ·)).getD "" ++ " align " ++ optNat al)
  | .call f fty args attrs => ("call", "@" ++ q f ++ " " ++ ty fty ++ " (" ++ vals args ++ ") attrs " ++ strs attrs)
  | .br t => ("br", lab t)
  | .condbr c t f => ("condbr", value c ++ ", " ++ lab t ++ ", " ++ lab f)
  | .switch c d cases =>
    ("switch", value c ++ ", " ++ lab d ++ " [" ++ ", ".intercalate (cases.map fun (v, l) => toString v ++ " " ++ lab l) ++ "]")
  | .ret v => ("ret", (v.map value).getD "") | .unreachable => ("unreachable", "")
  | .extractelement v i => ("extractelement", vals [v, i]) | .insertelement v e i => ("insertelement", vals [v, e, i])
  | .shufflevector a b m =>
    ("shufflevector", vals [a, b] ++ " mask [" ++ ", ".intercalate (m.map fun | some k => toString k | none => "u") ++ "]")
  | .extractvalue a idx => ("extractvalue", value a ++ " idx " ++ toString idx)
  | .insertvalue a e idx => ("insertvalue", vals [a, e] ++ " idx " ++ toString idx)
  | .atomicrmw o p v ord => ("atomicrmw", rmw o ++ " " ++ vals [p, v] ++ " " ++ ordering ord)
  | .cmpxchg p c n s f _ => ("cmpxchg", vals [p, c, n] ++ " " ++ ordering s ++ " " ++ ordering f)
  | .fence ord => ("fence", ordering ord)

def instr (i : Instr) : String :=
  let (name, rest) := op i.op
  s!"{i.line}: " ++ (i.res.map fun r => "%" ++ q r ++ " = ").getD ""
    ++ name ++ " " ++ ty i.ty ++ flags i.flags ++ (if rest.isEmpty then "" else " " ++ rest)
    ++ String.join (i.md.map fun (k, v) => " !" ++ q k ++ " " ++ q v)

def function (f : Function) : Array String := Id.run do
  let mut out := #[(if f.isDecl then "declare @" else "define @") ++ q f.name ++ " " ++ ty f.ret
    ++ s!" line {f.line} section " ++ optStr f.sect ++ " attrs " ++ strs f.attrs]
  for p in f.params do out := out.push ("  param " ++ ty p.ty ++ " %" ++ q p.name ++ " " ++ strs p.attrs)
  for b in f.blocks do
    out := out.push ("  block " ++ lab b.label)
    for i in b.instrs do out := out.push ("    " ++ instr i)
  return out

def global (g : GlobalVar) : String :=
  "global @" ++ q g.name ++ " " ++ ty g.ty ++ s!" as {g.as} " ++ (if g.isConst then "constant" else "global")
    ++ " linkage " ++ q g.linkage ++ " extinit " ++ toString g.externallyInitialized
    ++ " section " ++ optStr g.sect ++ " align " ++ optNat g.align ++ s!" line {g.line} init "
    ++ (g.init.map value).getD "none"

def argKind : ArgKind → String
  | .buffer => "buffer" | .builtin => "builtin" | .threadgroup => "threadgroup"
  | .texture => "texture" | .sampler => "sampler" | .raytracing => "raytracing" | .other => "other"

def kernel (k : KernelInfo) : Array String :=
  #["kernel @" ++ q k.name ++ " mwg " ++ optNat k.maxWorkGroupSize] ++ k.args.toArray.map fun a =>
    s!"  arg {a.index} " ++ argKind a.kind ++ " name " ++ q a.name ++ " type " ++ q a.typeName
      ++ " size " ++ optNat a.typeSize ++ " align " ++ optNat a.alignSize
      ++ " as " ++ optNat a.addressSpace ++ " loc " ++ optNat a.location
      ++ " access " ++ optStr a.access ++ " bufsize " ++ optNat a.bufferSize
      ++ " builtin " ++ optStr a.builtin ++ " unused " ++ toString a.unused ++ " raw " ++ strs a.raw

/-- The canonical text of `md`, a few lines at a time. -/
def module {m : Type → Type} [Monad m] (md : Module) (emit : Array String → m Unit) : m Unit := do
  emit #["triple " ++ q md.triple, "datalayout " ++ q md.datalayout]
  let tys : Array (String × String) :=
    (md.types.map (fun p => (p.1, ty p.2)) ++ md.opaqueTypes.map (·, "opaque")).toArray
  emit ((tys.qsort (·.1 < ·.1)).map fun p => "type %" ++ q p.1 ++ " = " ++ p.2)
  emit (md.globals.toArray.map global)
  for f in md.functions do emit (function f)
  for k in md.kernels do emit (kernel k)
  emit #["compile_options " ++ strs md.compileOptions, "static_inits " ++ strs md.staticInits]
  emit (md.functionConstants.toArray.map fun c =>
    "fc global " ++ optStr c.global ++ " type " ++ optStr c.type ++ " name " ++ optStr c.name ++ " index " ++ optNat c.index)
  emit (md.attrGroups.toArray.map fun (k, v) => "attributes " ++ q k ++ " " ++ q v)
  emit (md.metadata.map fun (k, v) => "md " ++ q k ++ " " ++ q v)

end AIRLean.IR.Dump
