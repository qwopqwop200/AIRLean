import AIRLean.IR.Syntax
import AIRLean.IR.Dump

/-!
# AIR printer

`Print.module` writes an `AIRLean.IR.Module` back as LLVM 14 text that `AIRLean.IR.Parse`
reads into the same module, up to line numbers (the round-trip test, `lake exe airlean-test airparse
--roundtrip`). What the AST drops is not printed: `tail`, call-site return and argument
attributes, `source_filename`. Metadata is printed from its raw text, so the kernel
descriptions, compile options and function constants come back from it.
-/

namespace AIRLean.IR.Print
open AIRLean.IR
open AIRLean.IR.Dump (q ty lab)

/-- Always quoted, `"` `\` and control characters as `\XX`. -/
def qq (s : String) : String :=
  let q' := Dump.q s
  if q'.startsWith "\"" then q' else "\"" ++ s ++ "\""

def hex (w : Nat) (n : Nat) : String :=
  let h := Dump.hexU n
  String.ofList (List.replicate (w - h.length) '0') ++ h

/-- An LLVM float literal for bits `b` of kind `k`: `0xH`, `0xR`, or the binary64 hex form
(exact for a binary32 value). -/
def floatLit (k : FKind) (b : Nat) : String :=
  match k with
  | .half => "0xH" ++ hex 4 b
  | .bfloat => "0xR" ++ hex 4 b
  | .double => "0x" ++ hex 16 b
  | .float =>
    let sign := b >>> 31
    let exp := (b >>> 23) % 256
    let mant := b % 2 ^ 23
    let d := if exp == 255 then (sign <<< 63) ||| (0x7FF <<< 52) ||| (mant <<< 29)
      else if exp == 0 && mant == 0 then sign <<< 63
      else if exp == 0 then   -- subnormal: normalise
        let p := Nat.log2 mant
        (sign <<< 63) ||| ((p + 1023 - 149 : Nat) <<< 52) ||| ((mant <<< (52 - p)) % 2 ^ 52)
      else (sign <<< 63) ||| ((exp + 1023 - 127) <<< 52) ||| (mant <<< 29)
    "0x" ++ hex 16 d

mutual
private def bareAux (fuel : Nat) (v : Value) (resolve : Ty → Ty) : String :=
  match fuel with
  | 0 => "..."
  | fuel + 1 =>
    match v with
    | .local n _ => "%" ++ q n
    | .global n _ => "@" ++ q n
    | .int _ v => toString v
    | .float (.float k) b => floatLit k b
    | .float _ b => toString b
    | .null _ => "null"
    | .undef _ => "undef"
    | .poison _ => "poison"
    | .zero _ => "zeroinitializer"
    | .agg t es =>
      let inner := ", ".intercalate (es.map (typedAux fuel · resolve))
      match resolve t with
      | .vec .. => "<" ++ inner ++ ">"
      | .arr .. => "[" ++ inner ++ "]"
      | .struct _ true => "<{ " ++ inner ++ " }>"
      | _ => "{ " ++ inner ++ " }"
    | .cexpr t e => cexprAux fuel t e resolve
    | .md s => s

private def typedAux (fuel : Nat) (v : Value) (resolve : Ty → Ty) : String :=
  match fuel with
  | 0 => "..."
  | fuel + 1 =>
    match v with
    | .md s => "metadata " ++ s
    | .local _ t | .global _ t | .int t _ | .float t _ | .null t | .undef t | .poison t
    | .zero t | .agg t _ | .cexpr t _ => ty t ++ " " ++ bareAux fuel v resolve

private def cexprAux (fuel : Nat) (t : Ty) (e : ConstExpr) (resolve : Ty → Ty) : String :=
  match fuel with
  | 0 => "..."
  | fuel + 1 =>
    match e with
    | .gep src inb base idx =>
      "getelementptr" ++ (if inb then " inbounds" else "") ++ " (" ++ ty src ++ ", "
        ++ ", ".intercalate ((base :: idx).map (typedAux fuel · resolve)) ++ ")"
    | .cast op v => op ++ " (" ++ typedAux fuel v resolve ++ " to " ++ ty t ++ ")"
    | .bin op fl a b =>
      Dump.binop op ++ String.join (fl.map (" " ++ ·)) ++ " (" ++ typedAux fuel a resolve ++ ", " ++ typedAux fuel b resolve ++ ")"
    | .icmp p a b => "icmp " ++ Dump.icmp p ++ " (" ++ typedAux fuel a resolve ++ ", " ++ typedAux fuel b resolve ++ ")"
    | .fcmp p a b => "fcmp " ++ Dump.fcmp p ++ " (" ++ typedAux fuel a resolve ++ ", " ++ typedAux fuel b resolve ++ ")"
    | .select c a b => "select (" ++ typedAux fuel c resolve ++ ", " ++ typedAux fuel a resolve ++ ", " ++ typedAux fuel b resolve ++ ")"
end

/-- A value without its type. -/
def bare (v : Value) (resolve : Ty → Ty := id) : String := bareAux 10000 v resolve

def typed (v : Value) (resolve : Ty → Ty := id) : String := typedAux 10000 v resolve

/-- A constant expression of type `t`. -/
def cexpr (t : Ty) (e : ConstExpr) (resolve : Ty → Ty := id) : String := cexprAux 10000 t e resolve

def flags (fl : Flags) : String := String.join (fl.map (" " ++ ·))

def align : Option Nat → String
  | some a => s!", align {a}"
  | none => ""

def vals (vs : List Value) (resolve : Ty → Ty := id) : String :=
  ", ".intercalate (vs.map (typed · resolve))

/-- The text after `%res = ` (or the whole instruction). -/
def op (i : Instr) (resolve : Ty → Ty := id) : String :=
  let fl := flags i.flags
  match i.op with
  | .bin o a b => Dump.binop o ++ fl ++ " " ++ ty i.ty ++ " " ++ bare a resolve ++ ", " ++ bare b resolve
  | .fneg a => "fneg" ++ fl ++ " " ++ typed a resolve
  | .freeze a => "freeze " ++ typed a resolve
  | .icmp p a b => "icmp " ++ Dump.icmp p ++ " " ++ typed a resolve ++ ", " ++ bare b resolve
  | .fcmp p a b => "fcmp" ++ fl ++ " " ++ Dump.fcmp p ++ " " ++ typed a resolve ++ ", " ++ bare b resolve
  | .select c a b => "select" ++ fl ++ " " ++ vals [c, a, b] resolve
  | .cast o v t => Dump.castop o ++ " " ++ typed v resolve ++ " to " ++ ty t
  | .phi inc =>
    "phi" ++ fl ++ " " ++ ty i.ty ++ " "
      ++ ", ".intercalate (inc.map fun (v, l) => "[ " ++ bare v resolve ++ ", " ++ lab l ++ " ]")
  | .gep src base idx => "getelementptr" ++ fl ++ " " ++ ty src ++ ", " ++ vals (base :: idx) resolve
  | .load t p al => "load" ++ fl ++ " " ++ ty t ++ ", " ++ typed p resolve ++ align al
  | .store v p al => "store" ++ fl ++ " " ++ vals [v, p] resolve ++ align al
  | .alloca t n al =>
    let asp := match i.ty with | .ptr _ a => if a == 0 then "" else s!", addrspace({a})" | _ => ""
    "alloca" ++ fl ++ " " ++ ty t ++ (match n with | some c => ", " ++ typed c resolve | none => "")
      ++ align al ++ asp
  | .call f fty args attrs =>
    "call" ++ fl ++ " " ++ ty fty ++ " @" ++ q f ++ "(" ++ vals args resolve ++ ")"
      ++ String.join (attrs.map (" " ++ ·))
  | .br t => "br label " ++ lab t
  | .condbr c t f => "br " ++ typed c resolve ++ ", label " ++ lab t ++ ", label " ++ lab f
  | .switch c d cases =>
    "switch " ++ typed c resolve ++ ", label " ++ lab d ++ " ["
      ++ String.join (cases.map fun (v, l) => " " ++ ty (Dump.valTy c) ++ s!" {v}, label " ++ lab l)
      ++ " ]"
  | .ret v => "ret " ++ (match v with | some v => typed v resolve | none => "void")
  | .unreachable => "unreachable"
  | .extractelement v k => "extractelement " ++ vals [v, k] resolve
  | .insertelement v e k => "insertelement " ++ vals [v, e, k] resolve
  | .shufflevector a b m =>
    "shufflevector " ++ vals [a, b] resolve ++ s!", <{m.length} x i32> <"
      ++ ", ".intercalate (m.map fun | some k => s!"i32 {k}" | none => "i32 undef") ++ ">"
  | .extractvalue a idx => "extractvalue " ++ typed a resolve ++ String.join (idx.map (s!", {·}"))
  | .insertvalue a e idx => "insertvalue " ++ vals [a, e] resolve ++ String.join (idx.map (s!", {·}"))
  | .atomicrmw o p v ord =>
    "atomicrmw" ++ fl ++ " " ++ Dump.rmw o ++ " " ++ vals [p, v] resolve ++ " " ++ Dump.ordering ord
  | .cmpxchg p c n s f _ =>
    "cmpxchg" ++ fl ++ " " ++ vals [p, c, n] resolve ++ " " ++ Dump.ordering s ++ " " ++ Dump.ordering f
  | .fence ord => "fence " ++ Dump.ordering ord

def instr (i : Instr) (resolve : Ty → Ty := id) : String :=
  "  " ++ (match i.res with | some r => "%" ++ q r ++ " = " | none => "") ++ op i resolve
    ++ String.join (i.md.map fun (k, v) => ", !" ++ k ++ " " ++ v)

def function (f : Function) (resolve : Ty → Ty := id) : Array String := Id.run do
  let va := f.attrs.head? == some "..."
  let attrs := if va then f.attrs.tail else f.attrs
  let ps := f.params.map (fun p => ty p.ty ++ String.join (p.attrs.map (" " ++ ·)) ++ " %" ++ q p.name)
  let head := (if f.isDecl then "declare " else "define ") ++ ty f.ret ++ " @" ++ q f.name ++ "("
    ++ ", ".intercalate (ps ++ if va then ["..."] else []) ++ ")"
    ++ String.join (attrs.map (" " ++ ·))
    ++ (match f.sect with | some s => " section " ++ qq s | none => "")
  if f.isDecl then return #[head]
  let mut out := #[head ++ " {"]
  for b in f.blocks do
    out := out.push (q b.label ++ ":")
    for i in b.instrs do out := out.push (instr i resolve)
  return out.push "}"

def global (g : GlobalVar) (resolve : Ty → Ty := id) : String :=
  "@" ++ q g.name ++ " = " ++ (if g.linkage.isEmpty then "" else g.linkage ++ " ")
    ++ (if g.as == 0 then "" else s!"addrspace({g.as}) ")
    ++ (if g.externallyInitialized then "externally_initialized " else "")
    ++ (if g.isConst then "constant " else "global ") ++ ty g.ty
    ++ (match g.init with | some v => " " ++ bare v resolve | none => "")
    ++ (match g.sect with | some s => ", section " ++ qq s | none => "")
    ++ align g.align

/-- The module as `.ll` text, a few lines at a time. -/
def module {m : Type → Type} [Monad m] (md : Module) (emit : Array String → m Unit) : m Unit := do
  let resolve := md.resolve
  emit #["target datalayout = \"" ++ md.datalayout ++ "\"",
         "target triple = \"" ++ md.triple ++ "\""]
  emit (md.types.toArray.map fun (n, t) => "%" ++ q n ++ " = type " ++ ty t)
  emit (md.opaqueTypes.toArray.map fun n => "%" ++ q n ++ " = type opaque")
  emit (md.globals.toArray.map (global · resolve))
  for f in md.functions do emit (function f resolve)
  emit (md.attrGroups.toArray.map fun (k, v) => "attributes " ++ k ++ " = { " ++ v ++ " }")
  emit (md.metadata.map fun (k, v) => k ++ " = " ++ v)

end AIRLean.IR.Print
