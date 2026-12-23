import AIRLean.IR.Parse

/-!
# One kernel of a module

`parseKernel b kernel` parses, of the `.ll` text `b`, what `kernel` uses: the kernel, the static
initialisers and every function they reach through the names that their instructions, the
globals they name and the kernel's metadata refer to (`load_kernel` in `tests/air_ref/parse.py`
reaches the same functions), with every named type, global, metadata line and attribute group of
the module (`Parse.scan`). The bodies of the other functions are not parsed: a construct the
parser does not take there does not stop the kernel, and a module of thousands of kernels costs
one pass over its lines. A function the kernel does not reach stays a declaration when a
global's initializer names it (a global's value may hold its address), and is left out
otherwise. Only the kernel's own `!air.kernel` node is read.

This is the module that the text trimmed to the kernel (`tests/trim_ref.py`, what the Lean
callers were given before) parses to, up to its metadata lines and attribute groups, which no
evaluator reads, and the declarations nothing in it names; the differential test is `tests/lean/test_lean_kernel.py`.

`parseKernel` checks what it returns (`rootsOk`, `closed`): the kernel and the static
initialisers are defined in it when the module defines them, and so is every function the module
defines that a function of the result names. `parseKernel_roots` and `parseKernel_closed` state
it: an evaluator that starts at the kernel and the static initialisers and calls only functions
that the instructions it runs name finds each one the module defines, with its body.
-/

namespace AIRLean.IR.Kernel
open AIRLean.IR AIRLean.IR.Parse AIRLean.IR.Lex

mutual
/-- The global names (globals and functions) a value refers to. -/
def valueRefs : Value → List String
  | .global n _ => [n]
  | .agg _ es => valuesRefs es
  | .cexpr _ e => cexprRefs e
  | _ => []

def valuesRefs : List Value → List String
  | [] => []
  | v :: vs => valueRefs v ++ valuesRefs vs

def cexprRefs : ConstExpr → List String
  | .gep _ _ b idx => valueRefs b ++ valuesRefs idx
  | .cast _ v => valueRefs v
  | .bin _ _ a b => valueRefs a ++ valueRefs b
  | .icmp _ a b => valueRefs a ++ valueRefs b
  | .fcmp _ a b => valueRefs a ++ valueRefs b
  | .select c a b => valueRefs c ++ valueRefs a ++ valueRefs b
end

mutual
/-- Does a value hold a constant `ptrtoint` expression? -/
def valuePtrtoint : Value → Bool
  | .agg _ es => valuesPtrtoint es
  | .cexpr _ e => cexprPtrtoint e
  | _ => false

def valuesPtrtoint : List Value → Bool
  | [] => false
  | v :: vs => valuePtrtoint v || valuesPtrtoint vs

def cexprPtrtoint : ConstExpr → Bool
  | .gep _ _ b idx => valuePtrtoint b || valuesPtrtoint idx
  | .cast op v => op == "ptrtoint" || valuePtrtoint v
  | .bin _ _ a b => valuePtrtoint a || valuePtrtoint b
  | .icmp _ a b => valuePtrtoint a || valuePtrtoint b
  | .fcmp _ a b => valuePtrtoint a || valuePtrtoint b
  | .select c a b => valuePtrtoint c || valuePtrtoint a || valuePtrtoint b
end

/-- The value operands of an instruction. -/
def opVals : Op → List Value
  | .bin _ a b => [a, b]
  | .fneg a => [a]
  | .freeze a => [a]
  | .icmp _ a b => [a, b]
  | .fcmp _ a b => [a, b]
  | .select c t f => [c, t, f]
  | .cast _ v _ => [v]
  | .phi inc => inc.map (·.1)
  | .gep _ b idx => b :: idx
  | .load _ p _ => [p]
  | .store v p _ => [v, p]
  | .alloca _ n _ => n.toList
  | .call _ _ args _ => args
  | .condbr c _ _ => [c]
  | .switch c _ _ => [c]
  | .ret v => v.toList
  | .extractelement v i => [v, i]
  | .insertelement v e i => [v, e, i]
  | .shufflevector a b _ => [a, b]
  | .extractvalue a _ => [a]
  | .insertvalue a e _ => [a, e]
  | .atomicrmw _ p v _ => [p, v]
  | .cmpxchg p c n _ _ _ => [p, c, n]
  | _ => []

/-- The global names an instruction refers to: its direct callee and its operands' names. -/
def opRefs (o : Op) : List String :=
  (match o with
   | .call f _ _ _ => if f == indirectCallee then [] else [f]
   | _ => []) ++ valuesRefs (opVals o)

/-- The global names a function's instructions refer to. -/
def fnRefs (f : Function) : List String :=
  f.blocks.toList.flatMap fun b => b.instrs.toList.flatMap fun i => opRefs i.op

/-- The global names an initializer refers to. -/
def globalRefs (g : GlobalVar) : List String := g.init.toList.flatMap valueRefs

/-- Does a global's initializer or an instruction of `m` hold a constant `ptrtoint` expression
(the text `ptrtoint (` of the kernel's code, which the finder taints)? -/
def ptrtointConst (m : Module) : Bool :=
  m.globals.any (fun g => g.init.any valuePtrtoint) ||
    m.functions.any fun f => f.blocks.any fun b => b.instrs.any fun i => valuesPtrtoint (opVals i.op)

/-- Does the module of `lines` define `n` (a `define` line)? -/
def defines (lines : OMap FnLines) (n : String) : Bool :=
  match lines.get? n with
  | some fl => fl.isDef
  | none => false

/-- Is `n` a function of `m` with a body? -/
def defined (m : Module) (n : String) : Bool := m.functions.any fun g => g.name == n && !g.isDecl

/-- The kernel and the static initialisers are defined in `m` where the module defines them. -/
def rootsOk (lines : OMap FnLines) (m : Module) (kernel : String) : Bool :=
  (kernel :: m.staticInits).all fun n => !defines lines n || defined m n

/-- Every function of the module that a function of `m` names is defined in `m`. -/
def closed (lines : OMap FnLines) (m : Module) : Bool :=
  m.functions.all fun f => (fnRefs f).all fun n => !defines lines n || defined m n

private def mdRefsAux (fuel : Nat) (md : MD) : List String × List Nat :=
  match fuel with
  | 0 => ([], [])
  | fuel + 1 =>
    match md with
    | .val v => (valueRefs v, [])
    | .ref r => ([], [r])
    | .tuple xs => xs.foldl (fun (a, b) x => let (c, d) := mdRefsAux fuel x; (a ++ c, b ++ d)) ([], [])
    | _ => ([], [])

/-- The global names in a metadata node's values, and the node references in it. -/
def mdRefs (md : MD) : List String × List Nat := mdRefsAux 10000 md

/-- The module of `kernel`: what it reaches, parsed, with the top-level items of `t`. -/
def build (t : Top) (lines : OMap FnLines) (kernel : String) : Except Err Module := do
  let L := t.L
  let types := t.types
  let get (r : Nat) : Except Err MD := do
    let some (txt, l) := t.mdRaw.get? r | throw ⟨0, s!"reference to undefined metadata !{r}"⟩
    mdNode txt l types
  -- the kernel's `!air.kernel`/`!air.vertex`/`!air.fragment`/`!air.mesh`/`!air.object` node
  let airKernels := Parse.entryRefs t
  let plain := kernel.toList.all fun c => c.isAlphanum || "-_$.".toList.contains c
  let mut knode : Option (Nat × MD) := none
  for r in airKernels do
    let some (txt, l) := t.mdRaw.get? r | continue
    if plain && (txt.splitOn kernel).length == 1 then continue
    if let .ok node := mdNode txt l types then
      if let .tuple xs := node then
        if let some (.val (.global kname _)) := (xs[0]? : Option MD) then
          if kname == kernel then
            knode := some (r, node)
            break
  let krefs := match knode with
    | some (r, _) => #[r]
    | none => airKernels
  -- the names the kernel's metadata refers to: its node, its argument list and the arguments'
  -- nodes, and its other nodes (`_load`)
  let mut todo : Array String := #[kernel]
  if let some (_, node) := knode then
    todo := todo ++ (mdRefs node).1.toArray
    if let .tuple xs := node then
      if let some (.ref ar) := (xs[2]? : Option MD) then
        let args ← get ar
        todo := todo ++ (mdRefs args).1.toArray
        for a in args.items do
          if let .ref x := a then
            let an ← get x
            todo := todo ++ (mdRefs an).1.toArray
            for y in (mdRefs an).2 do todo := todo ++ (mdRefs (← get y)).1.toArray
      for x in xs.extract 3 xs.size do
        if let .ref y := x then todo := todo ++ (mdRefs (← get y)).1.toArray
  -- the static initialisers: section `air.static_init`, and the functions `llvm.global_ctors` names
  for (n, fl) in lines.items do
    if fl.isDef && ((L.str fl.header).splitOn "section \"air.static_init\"").length > 1 then
      todo := todo.push n
  if let some g := t.globals.get? "llvm.global_ctors" then
    todo := todo ++ ((globalRefs g).filter fun n => (lines.get? n).isSome).toArray
  -- everything they reach
  let mut seen : Std.HashSet String := {}
  let mut parsed : Std.HashMap String Function := {}
  while h : todo.size > 0 do
    let n := todo[todo.size - 1]
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    if let some fl := lines.get? n then
      let f ← parseFn L types fl
      parsed := parsed.insert n f
      todo := todo ++ (fnRefs f).toArray
    else if let some g := t.globals.get? n then
      todo := todo ++ (globalRefs g).toArray
    else throw ⟨0, s!"reference to undefined global @{n}"⟩
  -- in the module's order: the reached functions, and declarations of the others a global names
  let named : Std.HashSet String := t.globals.values.foldl
    (fun s g => (globalRefs g).foldl (·.insert ·) s) {}
  let mut fns : OMap Function := {}
  for (n, fl) in lines.items do
    if let some f := parsed.get? n then fns := fns.insert n f
    else if named.contains n then
      let (f, _) ← runOn L fl.header types fnHeader
      fns := fns.insert n { f with sect := if fl.isDef then none else f.sect }
  assemble t fns krefs

/-- `m` when it passes `rootsOk` and `closed`. -/
def checked (lines : OMap FnLines) (kernel : String) (m : Module) : Except Err Module :=
  if !rootsOk lines m kernel then
    .error ⟨0, s!"kernel {kernel}: a root function is not defined in the module"⟩
  else if !closed lines m then .error ⟨0, s!"kernel {kernel}: a called function is left out"⟩
  else .ok m

/-- The module of what `kernel` uses in the `.ll` text `b` (module docstring). -/
def parseKernel (b : ByteArray) (kernel : String) : Except Err Module := do
  let (t, _, lines) ← scan b true
  checked lines kernel (← build t lines kernel)

theorem checked_ok {lines : OMap FnLines} {kernel : String} {m m' : Module}
    (h : checked lines kernel m = .ok m') :
    m' = m ∧ rootsOk lines m kernel = true ∧ closed lines m = true := by
  unfold checked at h
  by_cases h1 : rootsOk lines m kernel = true <;> by_cases h2 : closed lines m = true <;>
    simp_all <;> exact h.symm

theorem parseKernel_ok {b : ByteArray} {kernel : String} {m : Module}
    (h : parseKernel b kernel = .ok m) :
    ∃ t fs lines, scan b true = .ok (t, fs, lines) ∧ rootsOk lines m kernel = true ∧
      closed lines m = true := by
  unfold parseKernel at h
  cases hs : scan b true with
  | error e => simp [hs, bind, Except.bind] at h
  | ok r =>
    obtain ⟨t, fs, lines⟩ := r
    cases hb : build t lines kernel with
    | error e => simp [hs, hb, bind, Except.bind] at h
    | ok m' =>
      simp only [hs, hb, bind, Except.bind] at h
      obtain ⟨rfl, h1, h2⟩ := checked_ok h
      exact ⟨t, fs, lines, rfl, h1, h2⟩

/-- The kernel and each static initialiser of the result that the module defines is defined in
it, with its body. -/
theorem parseKernel_roots {b : ByteArray} {kernel : String} {m : Module}
    (h : parseKernel b kernel = .ok m) :
    ∃ t fs lines, scan b true = .ok (t, fs, lines) ∧
      ∀ n ∈ kernel :: m.staticInits, defines lines n = true →
        ∃ g ∈ m.functions, g.name = n ∧ g.isDecl = false := by
  obtain ⟨t, fs, lines, hs, hr, _⟩ := parseKernel_ok h
  refine ⟨t, fs, lines, hs, fun n hn hd => ?_⟩
  have := List.all_eq_true.mp hr n hn
  simp only [hd, Bool.not_true, Bool.false_or, defined, List.any_eq_true, Bool.and_eq_true,
    beq_iff_eq, Bool.not_eq_true'] at this
  exact this

/-- Every function of the module that a function of the result names (a callee, or a function
whose address an instruction takes) is defined in the result, with its body. -/
theorem parseKernel_closed {b : ByteArray} {kernel : String} {m : Module}
    (h : parseKernel b kernel = .ok m) :
    ∃ t fs lines, scan b true = .ok (t, fs, lines) ∧
      ∀ f ∈ m.functions, ∀ n ∈ fnRefs f, defines lines n = true →
        ∃ g ∈ m.functions, g.name = n ∧ g.isDecl = false := by
  obtain ⟨t, fs, lines, hs, _, hc⟩ := parseKernel_ok h
  refine ⟨t, fs, lines, hs, fun f hf n hn hd => ?_⟩
  have := List.all_eq_true.mp (List.all_eq_true.mp hc f hf) n hn
  simp only [hd, Bool.not_true, Bool.false_or, defined, List.any_eq_true, Bool.and_eq_true,
    beq_iff_eq, Bool.not_eq_true'] at this
  exact this

end AIRLean.IR.Kernel
