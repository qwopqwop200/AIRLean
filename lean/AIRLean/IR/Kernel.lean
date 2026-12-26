import AIRLean.IR.Parse

/-!
# One kernel of a module (`parseKernel`)
-/

namespace AIRLean.IR.Kernel
open AIRLean.IR AIRLean.IR.Parse AIRLean.IR.Lex

mutual
private def foldVal {α} (z : α) (comb : α → α → α) (onGlobal : String → α) (onCast : String → α) : Value → α
  | .global n _ => onGlobal n
  | .agg _ es => foldVals z comb onGlobal onCast es
  | .cexpr _ e => foldCExpr z comb onGlobal onCast e
  | _ => z

private def foldVals {α} (z : α) (comb : α → α → α) (onGlobal : String → α) (onCast : String → α) : List Value → α
  | [] => z
  | v :: vs => comb (foldVal z comb onGlobal onCast v) (foldVals z comb onGlobal onCast vs)

private def foldCExpr {α} (z : α) (comb : α → α → α) (onGlobal : String → α) (onCast : String → α) : ConstExpr → α
  | .gep _ _ b idx => comb (foldVal z comb onGlobal onCast b) (foldVals z comb onGlobal onCast idx)
  | .cast op v => comb (onCast op) (foldVal z comb onGlobal onCast v)
  | .bin _ _ a b | .icmp _ a b | .fcmp _ a b => comb (foldVal z comb onGlobal onCast a) (foldVal z comb onGlobal onCast b)
  | .select c a b => comb (comb (foldVal z comb onGlobal onCast c) (foldVal z comb onGlobal onCast a)) (foldVal z comb onGlobal onCast b)
end

/-- Global names a value refers to. -/
def valueRefs : Value → List String := foldVal [] (· ++ ·) (fun n => [n]) (fun _ => [])
def valuesRefs : List Value → List String := foldVals [] (· ++ ·) (fun n => [n]) (fun _ => [])
def cexprRefs : ConstExpr → List String := foldCExpr [] (· ++ ·) (fun n => [n]) (fun _ => [])

/-- Does a value hold a constant `ptrtoint` expression? -/
def valuePtrtoint : Value → Bool := foldVal false (· || ·) (fun _ => false) (· == "ptrtoint")
def valuesPtrtoint : List Value → Bool := foldVals false (· || ·) (fun _ => false) (· == "ptrtoint")
def cexprPtrtoint : ConstExpr → Bool := foldCExpr false (· || ·) (fun _ => false) (· == "ptrtoint")

/-- The value operands of an instruction. -/
def opVals : Op → List Value
  | .fneg a | .freeze a | .cast _ a _ | .load _ a _ | .condbr a _ _ | .switch a _ _ | .extractvalue a _ => [a]
  | .bin _ a b | .icmp _ a b | .fcmp _ a b | .store a b _ | .extractelement a b
  | .shufflevector a b _ | .insertvalue a b _ | .atomicrmw _ a b _ => [a, b]
  | .select a b c | .insertelement a b c | .cmpxchg a b c _ _ _ => [a, b, c]
  | .alloca _ n _ | .ret n => n.toList
  | .phi inc => inc.map (·.1)
  | .gep _ b idx => b :: idx
  | .call _ _ args _ => args
  | _ => []

def opRefs (o : Op) : List String :=
  (match o with | .call f _ _ _ => if f == indirectCallee then [] else [f] | _ => []) ++ valuesRefs (opVals o)

def fnRefs (f : Function) : List String :=
  f.blocks.toList.flatMap fun b => b.instrs.toList.flatMap fun i => opRefs i.op

def globalRefs (g : GlobalVar) : List String := g.init.toList.flatMap valueRefs

def ptrtointConst (m : Module) : Bool :=
  m.globals.any (fun g => g.init.any valuePtrtoint) ||
    m.functions.any fun f => f.blocks.any fun b => b.instrs.any fun i => valuesPtrtoint (opVals i.op)

def defines (lines : OMap FnLines) (n : String) : Bool :=
  (lines.get? n).any (·.isDef)

def defined (m : Module) (n : String) : Bool := m.functions.any fun g => g.name == n && !g.isDecl

def rootsOk (lines : OMap FnLines) (m : Module) (kernel : String) : Bool :=
  (kernel :: m.staticInits).all fun n => !defines lines n || defined m n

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

def mdRefs (md : MD) : List String × List Nat := mdRefsAux 10000 md

/-- The module of `kernel`: what it reaches, parsed, with the top-level items of `t`. -/
def build (t : Top) (lines : OMap FnLines) (kernel : String) : Except Err Module := do
  let L := t.L; let types := t.types
  let get (r : Nat) : Except Err MD := do
    let some (txt, l) := t.mdRaw.get? r | throw ⟨0, s!"reference to undefined metadata !{r}"⟩
    mdNode txt l types
  let airKernels := Parse.entryRefs t
  let plain := kernel.toList.all fun c => c.isAlphanum || "-_$.".toList.contains c
  let mut knode : Option (Nat × MD) := none
  for r in airKernels do
    let some (txt, l) := t.mdRaw.get? r | continue
    if plain && (txt.splitOn kernel).length == 1 then continue
    if let .ok node := mdNode txt l types then
      if let .tuple xs := node then
        if let some (.val (.global kname _)) := (xs[0]? : Option MD) then
          if kname == kernel then knode := some (r, node); break
  let krefs := match knode with | some (r, _) => #[r] | none => airKernels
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
  for (n, fl) in lines.items do
    if fl.isDef && ((L.str fl.header).splitOn "section \"air.static_init\"").length > 1 then
      todo := todo.push n
  if let some g := t.globals.get? "llvm.global_ctors" then
    todo := todo ++ ((globalRefs g).filter fun n => (lines.get? n).isSome).toArray
  let mut seen : Std.HashSet String := {}
  let mut parsed : Std.HashMap String Function := {}
  while h : todo.size > 0 do
    let n := todo[todo.size - 1]; todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    if let some fl := lines.get? n then
      let f ← parseFn L types fl
      parsed := parsed.insert n f
      todo := todo ++ (fnRefs f).toArray
    else if let some g := t.globals.get? n then todo := todo ++ (globalRefs g).toArray
    else throw ⟨0, s!"reference to undefined global @{n}"⟩
  let named : Std.HashSet String := t.globals.values.foldl (fun s g => (globalRefs g).foldl (·.insert ·) s) {}
  let mut fns : OMap Function := {}
  for (n, fl) in lines.items do
    if let some f := parsed.get? n then fns := fns.insert n f
    else if named.contains n then
      let (f, _) ← runOn L fl.header types fnHeader
      fns := fns.insert n { f with sect := if fl.isDef then none else f.sect }
  assemble t fns krefs

def checked (lines : OMap FnLines) (kernel : String) (m : Module) : Except Err Module :=
  if !rootsOk lines m kernel then .error ⟨0, s!"kernel {kernel}: a root function is not defined in the module"⟩
  else if !closed lines m then .error ⟨0, s!"kernel {kernel}: a called function is left out"⟩
  else .ok m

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
  | error _ => simp [hs, bind, Except.bind] at h
  | ok r =>
    obtain ⟨t, fs, lines⟩ := r
    cases hb : build t lines kernel with
    | error _ => simp [hs, hb, bind, Except.bind] at h
    | ok m' =>
      simp only [hs, hb, bind, Except.bind] at h
      obtain ⟨rfl, h1, h2⟩ := checked_ok h
      exact ⟨t, fs, lines, rfl, h1, h2⟩

private theorem defined_of_ok {lines : OMap FnLines} {m : Module} {n : String}
    (h : (!defines lines n || defined m n) = true) (hd : defines lines n = true) :
    ∃ g ∈ m.functions, g.name = n ∧ g.isDecl = false := by
  simpa only [hd, Bool.not_true, Bool.false_or, defined, List.any_eq_true, Bool.and_eq_true,
    beq_iff_eq, Bool.not_eq_true'] using h

theorem parseKernel_roots {b : ByteArray} {kernel : String} {m : Module}
    (h : parseKernel b kernel = .ok m) :
    ∃ t fs lines, scan b true = .ok (t, fs, lines) ∧
      ∀ n ∈ kernel :: m.staticInits, defines lines n = true →
        ∃ g ∈ m.functions, g.name = n ∧ g.isDecl = false := by
  obtain ⟨t, fs, lines, hs, hr, _⟩ := parseKernel_ok h
  exact ⟨t, fs, lines, hs, fun n hn => defined_of_ok (List.all_eq_true.mp hr n hn)⟩

theorem parseKernel_closed {b : ByteArray} {kernel : String} {m : Module}
    (h : parseKernel b kernel = .ok m) :
    ∃ t fs lines, scan b true = .ok (t, fs, lines) ∧
      ∀ f ∈ m.functions, ∀ n ∈ fnRefs f, defines lines n = true →
        ∃ g ∈ m.functions, g.name = n ∧ g.isDecl = false := by
  obtain ⟨t, fs, lines, hs, _, hc⟩ := parseKernel_ok h
  exact ⟨t, fs, lines, hs, fun f hf n hn => defined_of_ok (List.all_eq_true.mp (List.all_eq_true.mp hc f hf) n hn)⟩

end AIRLean.IR.Kernel
