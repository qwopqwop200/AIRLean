import AIRLean.IR.Syntax

/-!
# The Lean parse against Python's JSON encoding

Before the Lean parser, `overflowcheck` read the module that `tests/air_ref/parse.py` parsed, as
the JSON of `tests/air_ref/tojson.py` (`IR/FromJson.lean`). `view m` keeps of a parsed module
exactly what that JSON carries, and `diff` names the first place where two modules differ.
`lake exe airlean-test airparse --json` compares, file by file, `view (Parse.parseModule text)` with
`view (FromJson.module json)` (`tests/lean/test_lean_parse.py`): the executables that read the Lean
parse get the module they got from Python, on every module of the corpus.
-/

namespace AIRLean.IR.ParseJson
open AIRLean.IR

deriving instance BEq for Value, ConstExpr
deriving instance BEq for Op, Instr, Block, Param, Function, GlobalVar, KernelArg, KernelInfo

/-- `m` with only the fields `tests/air_ref/tojson.py` encodes; the others take their defaults, as
`FromJson.module` leaves them. -/
def view (m : Module) : Module :=
  { datalayout := m.datalayout, types := m.types
    globals := m.globals.map fun g =>
      { name := g.name, ty := g.ty, as := g.as, init := g.init, isConst := g.isConst,
        line := g.line }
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

/-- The first position where two lists differ, with both elements. -/
def listDiff {α : Type} [BEq α] [Repr α] (what : String) (xs ys : List α) : Option String :=
  if xs.length != ys.length then some s!"{what}: {xs.length} vs {ys.length}"
  else (xs.zip ys).findSome? fun (x, y) =>
    if x == y then none else some s!"{what}: {reprStr x} | {reprStr y}"

def fnDiff (f g : Function) : Option String :=
  if { f with blocks := #[] } != { g with blocks := #[] } then
    some s!"function {f.name}: {reprStr { f with blocks := #[] }} | {reprStr { g with blocks := #[] }}"
  else if f.blocks.size != g.blocks.size then
    some s!"function {f.name}: {f.blocks.size} vs {g.blocks.size} blocks"
  else (f.blocks.toList.zip g.blocks.toList).findSome? fun (b, c) =>
    if b.label != c.label then some s!"function {f.name}: block {b.label} | {c.label}"
    else listDiff s!"function {f.name} block {b.label}" b.instrs.toList c.instrs.toList

/-- `none` when `view a` and `view b` are equal, else where they first differ. -/
def diff (a b : Module) : Option String :=
  let a := view a
  let b := view b
  if a.datalayout != b.datalayout then some s!"datalayout: {a.datalayout} | {b.datalayout}"
  else listDiff "types" a.types b.types
    <|> listDiff "globals" a.globals b.globals
    <|> listDiff "kernels" a.kernels b.kernels
    <|> (if a.functions.length != b.functions.length then
          some s!"functions: {a.functions.length} vs {b.functions.length}"
        else (a.functions.zip b.functions).findSome? fun (f, g) => fnDiff f g)

end AIRLean.IR.ParseJson
