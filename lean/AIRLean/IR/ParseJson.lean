import AIRLean.IR.Syntax

/-!
# The Lean parse against Python's JSON encoding
-/

namespace AIRLean.IR.ParseJson
open AIRLean.IR

deriving instance BEq for Value, ConstExpr
deriving instance BEq for Op, Instr, Block, Param, Function, GlobalVar, KernelArg, KernelInfo

/-- `m` with only the fields `tojson.py` encodes; others take defaults as `FromJson.module` leaves them. -/
def view (m : Module) : Module :=
  { datalayout := m.datalayout, types := m.types
    globals := m.globals.map fun g =>
      { name := g.name, ty := g.ty, as := g.as, init := g.init, isConst := g.isConst, line := g.line }
    functions := m.functions.map fun f =>
      { name := f.name, ret := f.ret, line := f.line,
        params := f.params.map fun p => { ty := p.ty, name := p.name }
        blocks := f.blocks.map fun b => { b with instrs := b.instrs.map ({ · with md := [] }) } }
    kernels := m.kernels.map fun k =>
      { name := k.name
        args := k.args.map fun a =>
          { index := a.index, kind := a.kind, name := a.name, typeName := a.typeName,
            typeSize := a.typeSize, location := a.location, bufferSize := a.bufferSize,
            addressSpace := a.addressSpace, builtin := a.builtin } } }

private def zipDiff {α : Type} (what : String) (xs ys : List α)
    (cmp : α → α → Option String) (unit : String := "") : Option String :=
  if xs.length != ys.length then some s!"{what}: {xs.length} vs {ys.length}{unit}"
  else (xs.zip ys).findSome? fun (x, y) => cmp x y

/-- The first position where two lists differ, with both elements. -/
def listDiff {α : Type} [BEq α] [Repr α] (what : String) (xs ys : List α) : Option String :=
  zipDiff what xs ys fun x y => if x == y then none else some s!"{what}: {reprStr x} | {reprStr y}"

def fnDiff (f g : Function) : Option String :=
  if { f with blocks := #[] } != { g with blocks := #[] } then
    some s!"function {f.name}: {reprStr { f with blocks := #[] }} | {reprStr { g with blocks := #[] }}"
  else zipDiff s!"function {f.name}" f.blocks.toList g.blocks.toList (unit := " blocks") fun b c =>
    if b.label != c.label then some s!"function {f.name}: block {b.label} | {c.label}"
    else listDiff s!"function {f.name} block {b.label}" b.instrs.toList c.instrs.toList

/-- `none` when `view a` and `view b` are equal, else where they first differ. -/
def diff (a b : Module) : Option String :=
  let a := view a; let b := view b
  if a.datalayout != b.datalayout then some s!"datalayout: {a.datalayout} | {b.datalayout}"
  else listDiff "types" a.types b.types
    <|> listDiff "globals" a.globals b.globals
    <|> listDiff "kernels" a.kernels b.kernels
    <|> zipDiff "functions" a.functions b.functions fnDiff

end AIRLean.IR.ParseJson
