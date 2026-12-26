import AIRLean.Sem.Eval
import AIRLean.Sem.MonitorCore
import AIRLean.Sem.FastDiv
import AIRLean.Sem.IntDefs

/-! Operand-dependent GPU approximation rules (`Monitor.Env.approxAt`). -/

namespace AIRLean.Sem.ApproxRules
open AIRLean.IR AIRLean.Sem AIRLean.Sem.Eval AIRLean.Sem.Monitor

inductive Pred where
  | udivBig | zero | ones (m : UInt64) | halfInf | denormal32
  | inexactRcp | nanOrZero | nan | nonfinite | nonNormal
  deriving Inhabited, BEq

inductive Cond where
  | lane (x : Opnd) (p : Pred)
  | contract (ps : Array (Opnd × Opnd)) (k : FKind)
  | unflushed (op : BinOp) (a b : Opnd)
  | ties (xs : Array Opnd)
  | twoNaN (a b c : Opnd)
  deriving Inhabited

inductive ARule where
  | none | always | when (cs : Array Cond) (exact : Bool)
  deriving Inhabited

def udivWrongFrom : UInt64 := 0xFFFFFF80
def two32 : UInt64 := 0x100000000

structure Info where
  nparams : Nat
  defs : Array (Option POp)
  phis : Array (Array Opnd)
  stores : Array (Option (Array Opnd))
  foldT : Array (Array Bool)
  loadT : Array (Array Bool)
  narrow : Array Bool

private def opndFlag (arr : Array Bool) (constVal : Bool) : Opnd → Bool
  | .const _ => constVal | .reg r => arr.getD r false

def Info.defOf (I : Info) (r : Nat) : Option POp := (I.defs[r]?).getD Option.none
def Info.isParam (I : Info) (r : Nat) : Bool := r ≥ 1 && r ≤ I.nparams
def Info.isPhi (I : Info) (r : Nat) : Bool := !(I.phis.getD r #[]).isEmpty
def Info.folds (I : Info) (o : Opnd) (d : Nat := 8) : Bool := opndFlag (I.foldT.getD d #[]) true o
def Info.loaded (I : Info) (o : Opnd) (d : Nat := 8) : Bool := opndFlag (I.loadT.getD d #[]) false o
def Info.isNarrow (I : Info) : Opnd → Bool := opndFlag I.narrow false

private def ptrBase : POp → Option Opnd
  | .gep _ _ b _ _ | .cast .bitcast _ _ _ b _ | .cast .addrspacecast _ _ _ b _ => some b
  | _ => Option.none

def memRoot (defs : Array (Option POp)) (p : Opnd) : Opnd × Array Opnd := Id.run do
  let mut p := p; let mut idx : Array Opnd := #[]
  for _ in [0:32] do
    match p with
    | .reg r => match (defs[r]?).getD Option.none with
      | some (.gep _ _ b is _) => idx := idx ++ is; p := b
      | some op => match ptrBase op with | some a => p := a | Option.none => return (p, idx)
      | Option.none => return (p, idx)
    | .const _ => return (p, idx)
  return (p, idx)

def edgesOf : POp → List Edge
  | .br e => [e]
  | .condbr _ t e => [t, e]
  | .switch _ e cs => e :: cs.toList.map (·.2)
  | _ => []

def parts (n : String) : List String := n.splitOn "."

def stripFP (nm : String) : String :=
  let nm := ((nm.dropPrefix? "fast_").map (·.toString)).getD nm
  ((nm.dropPrefix? "precise_").map (·.toString)).getD nm

def info (f : PFn) : Info := Id.run do
  let n := f.nregs
  let mut defs : Array (Option POp) := Array.replicate n Option.none
  let mut phis : Array (Array Opnd) := Array.replicate n #[]
  let mut rootA : Array Nat := Array.replicate n 0
  let mut stores : Array (Option (Array Opnd)) := Array.replicate n Option.none
  for i in f.code do
    if i.dst != 0 then
      defs := defs.setIfInBounds i.dst (some i.op)
      if i.op matches .alloca .. then
        rootA := rootA.setIfInBounds i.dst i.dst
        stores := stores.setIfInBounds i.dst (some #[])
    for e in edgesOf i.op do
      for (dst, src) in e.moves do phis := phis.modify dst (·.push src)
  let mut changed := true
  while changed do
    changed := false
    for i in f.code do
      if i.dst != 0 && rootA.getD i.dst 0 == 0 then
        if let some (.reg b) := ptrBase i.op then
          let r := rootA.getD b 0
          if r != 0 then rootA := rootA.setIfInBounds i.dst r; changed := true
  let rootOf : Opnd → Nat | .reg x => rootA.getD x 0 | .const _ => 0
  for i in f.code do
    let rd := FastDiv.reads i
    for k in [0:rd.size] do
      let r := rootOf rd[k]!
      if r != 0 && (stores.getD r Option.none).isSome then
        let ok := match i.op with
          | .load .. => true
          | .ext name _ _ => name.startsWith "llvm.lifetime."
          | op => (ptrBase op).isSome && k == 0
        if let .store _ x _ _ := i.op then
          if k == 1 then stores := stores.modify r (·.map (·.push x)) else stores := stores.setIfInBounds r Option.none
        else if !ok then stores := stores.setIfInBounds r Option.none
    for e in edgesOf i.op do
      for (_, src) in e.moves do
        let r := rootOf src
        if r != 0 then stores := stores.setIfInBounds r Option.none
  let defOf (r : Nat) : Option POp := (defs[r]?).getD Option.none
  let isParam (r : Nat) : Bool := r ≥ 1 && r ≤ f.nparams
  let mut foldT : Array (Array Bool) := #[Array.replicate n false]
  let mut loadT : Array (Array Bool) := #[Array.ofFn (n := n) fun r => isParam r.val]
  for _ in [0:8] do
    let pf := foldT.back!; let pl := loadT.back!
    let atPf := opndFlag pf true
    let fd : Array Bool := Array.ofFn (n := n) fun ⟨r, _⟩ =>
      if isParam r then false else match defOf r with
      | Option.none | some (.alloca ..) => false
      | some (.call ..) | some (.fault _) => true
      | some (.load _ p _) =>
        let (root, idx) := memRoot defs p
        match root with
        | .reg q => match defOf q with
          | some (.alloca ..) => (stores.getD q Option.none).elim true (·.any atPf)
          | some (.load ..) => atPf root
          | _ => false
        | .const c => (match c with | .ptr as _ => as != 3 | _ => true) && idx.all atPf
      | some (.select _ a b _) => atPf a && atPf b
      | some op => let xs := FastDiv.reads { op, line := 0 }; !xs.isEmpty && xs.all atPf
    let ld : Array Bool := Array.ofFn (n := n) fun ⟨r, _⟩ =>
      if isParam r then true else match defOf r with
      | some (.load _ p _) => match (memRoot defs p).1 with
        | .reg q => match defOf q with
          | some (.alloca ..) => (stores.getD q Option.none).elim false fun vs => !vs.isEmpty && vs.all (opndFlag pl false)
          | _ => !pf.getD q false
        | .const (.ptr as p) => as == 3 && p.alloc ≥ firstId
        | .const _ => false
      | _ => false
    foldT := foldT.push fd; loadT := loadT.push ld
  let mut narrow : Array Bool := Array.replicate n false
  changed := true
  while changed do
    changed := false
    let nr := opndFlag narrow false
    for i in f.code do
      if i.dst != 0 && !narrow.getD i.dst false then
        let yes := match i.op with
          | .cast .fpext _ src _ _ _ => (laneOf src matches .float .half | .float .bfloat)
          | .fneg _ _ a | .extractelement a _ _ => nr a
          | .insertelement a b _ _ | .shufflevector a b _ _ => nr a || nr b
          | .ext name _ as => match parts name with
            | ["air", "convert", "f", dt, "f", st] => dt.endsWith "f32" && (st.endsWith "f16" || st.endsWith "bf16")
            | p :: fam :: _ =>
              (p == "air" || p == "llvm") && ["fabs", "rint", "floor", "ceil", "trunc", "round"].contains fam &&
                (as[0]?).any nr
            | _ => false
          | _ => false
        if yes then narrow := narrow.setIfInBounds i.dst true; changed := true
    for r in [0:n] do
      if !narrow.getD r false && (phis.getD r #[]).any nr then
        narrow := narrow.setIfInBounds r true; changed := true
  return { nparams := f.nparams, defs, phis, stores, foldT, loadT, narrow }

private def splatOf {α : Type} (p : Val → Option α) (nonZero : α → Bool) (same : α → α → Bool) : Opnd → Option α
  | .const (.vec es) => do
    let x ← es[0]?.bind p
    if nonZero x && es.all fun v => (p v).any (same x) then some x else Option.none
  | .const v => p v
  | .reg _ => Option.none

def constFloat (o : Opnd) : Option _root_.Float :=
  (splatOf (fun | .flt k b => some (k, b) | _ => Option.none) (·.2 != 0) (· == ·) o).map fun (k, b) => Float.toF64 k b

def constFloatZ : Opnd → Option _root_.Float
  | o@(.const (.vec es)) =>
    constFloat o <|> (if !es.isEmpty && es.all (fun | .flt _ 0 => true | _ => false) then some 0 else Option.none)
  | o => constFloat o

def lanesOf : Val → Array Val | .vec es => es | v => #[v]

def intSplat (o : Opnd) : Option UInt64 :=
  (splatOf (fun | .int w v => some (w, v) | _ => Option.none) (·.2 != 0) (· == ·) o).map (·.2)

def isOne : Opnd → Bool
  | .const v => let ls := lanesOf v; !ls.isEmpty && ls.all fun | .flt k b => Float.toF64 k b == 1 | _ => false
  | .reg _ => false

def halfInexact (I : Info) : Opnd → Bool
  | o@(.reg _) => I.folds o
  | .const v => (lanesOf v).any fun
    | .flt k b => let x := Float.toF64 k b
      x == x && Float.toF64 .half (Float.cvtR .double .half (Float.rndFor .half) x.toBits) != x
    | _ => false

def intHalfInexact (I : Info) : Opnd → Bool
  | o@(.reg _) => I.folds o
  | .const v => (lanesOf v).any fun | .int _ x => 2048 < x && x < 0 - 2048 | .ptr .. => true | _ => false

def directArms (I : Info) : Opnd → Option (Array Opnd)
  | .reg r =>
    if I.isPhi r then some (I.phis.getD r #[]) else
    match I.defOf r with
    | some (.select _ a b _) => some #[a, b]
    | some (.load _ p _) => match (memRoot I.defs p).1 with
      | .reg q => match I.defOf q with | some (.alloca ..) => I.stores.getD q Option.none | _ => some #[]
      | .const _ => some #[]
    | _ => some #[]
  | .const _ => some #[]

def arms (I : Info) (o : Opnd) : Nat → Option (Array Opnd)
  | 0 => some #[o]
  | d + 1 => match directArms I o with
    | Option.none => Option.none
    | some xs => if xs.isEmpty then some #[o] else xs.foldlM (fun acc x => (acc ++ ·) <$> arms I x d) #[]

def convArms (I : Info) (a : Opnd) (d : Nat) : Bool := (arms I a d).elim true (·.any (intHalfInexact I))

private def mcoTailWith (I : Info) (go : Opnd → Bool) (o : Opnd) : Bool :=
  match directArms I o with
  | Option.none => true
  | some xs =>
    if !xs.isEmpty then xs.any fun a => halfInexact I a || go a
    else match o with
      | .reg r => match I.defOf r with
        | some (.ext n _ as) => match parts n with
          | "air" :: fam :: _ =>
            if ["fmin", "fmax", "fast_fmin", "fast_fmax"].contains fam then as.any (halfInexact I)
            else (fam == "clamp" || fam == "fast_clamp") && as.size == 3 && halfInexact I as[2]!
          | _ => false
        | _ => false
      | .const _ => false

def mco (I : Info) (o : Opnd) : Nat → Bool
  | 0 => false
  | d + 1 =>
    let o := match o with
      | .reg r => match I.defOf r with | some (.extractelement a@(.reg _) _ _) => a | _ => o
      | _ => o
    match o with
    | .const _ => false
    | .reg r =>
      if I.isParam r || (!I.isPhi r && (I.defOf r).isNone) then false else
      match if I.isPhi r then Option.none else I.defOf r with
      | some (.call ..) => true
      | some (.cast .uitofp _ _ _ a _) | some (.cast .sitofp _ _ _ a _) => convArms I a (d + 1)
      | some (.ext n _ as) =>
        if n.startsWith "air.convert.f." then (as[0]?).any (convArms I · (d + 1)) else mcoTailWith I (mco I · d) o
      | _ => mcoTailWith I (mco I · d) o

def usersOf (f : PFn) : Array (Array (Option Nat)) := Id.run do
  let mut us : Array (Array (Option Nat)) := Array.replicate f.nregs #[]
  for pc in [0:f.code.size] do
    let i := f.code[pc]!
    for o in FastDiv.reads i do if let .reg x := o then us := us.modify x (·.push (some pc))
    for e in edgesOf i.op do for (_, src) in e.moves do
      if let .reg x := src then us := us.modify x (·.push Option.none)
  return us

def nanTestsOnly (f : PFn) (us : Array (Array (Option Nat))) (r : Nat) (k : FKind) (w : Nat) : Bool :=
  let e : Option UInt64 := match k with
    | .float => some 0x7F800000 | .half => some 0x7C00 | .bfloat => some 0x7F80 | .double => Option.none
  let full := mask w
  e.any fun e => (us.getD r #[]).all fun
    | Option.none => false
    | some pc => match ((f.code[pc]?).map fun i => (i.op, i.dst) : Option (POp × Nat)) with
      | some (.ibin .and _ _ (.reg x) b, dst) => (intSplat b).any fun m =>
          x == r && dst != 0 && m &&& e == e &&
          let man := ((1 <<< (w - 1).toUInt64) - 1) &&& ~~~e
          let lo := e ||| (if m &&& man == man then 1 else 0)
          let hi := m &&& full
          let signedOk := hi >>> (w - 1).toUInt64 == 0
          (us.getD dst #[]).all fun
            | Option.none => false
            | some pc' => match ((f.code[pc']?).map (·.op) : Option POp) with
              | some (.icmp p _ (.reg y) c) => (intSplat c).any fun k =>
                let k := k &&& full
                let signed := p matches .sgt | .sge | .slt | .sle
                y == dst && !(signed && !signedOk) &&
                  (if p == .eq || p == .ne then !(lo ≤ k && k ≤ hi && lo != hi)
                   else Int.icmp p w lo k == Int.icmp p w hi k)
              | _ => false
      | _ => false

private def contractSource (I : Info) (contractFl : Flags → Bool) : Nat → Opnd → Option (Bool × Opnd × Opnd)
  | 0, _ | _ + 1, .const _ => Option.none
  | d + 1, .reg r => match I.defOf r with
    | some (.fneg _ _ a) => contractSource I contractFl d a
    | some (.fbin .fmul fl _ x y) => if contractFl fl then some (false, x, y) else Option.none
    | some (.fbin .fdiv fl _ x y) => if contractFl fl then some (true, x, y) else Option.none
    | _ => Option.none

def analyze (f : PFn) : Array ARule × (Opnd → Bool) := Id.run do
  let I := info f; let us := usersOf f
  let folds := I.folds; let loaded := I.loaded
  let isReg (o : Opnd) : Bool := o matches .reg _
  let contractFl (fl : Flags) : Bool := fl.any fun x => x == "fast" || x == "contract"
  let source := contractSource I contractFl
  let mk (cs : Array Cond) (exact : Bool) : ARule := if cs.isEmpty && !exact then .none else .when cs exact
  let fbinRule (op : BinOp) (fl : Flags) (k : FKind) (a b : Opnd) : ARule := Id.run do
    if (op == .fdiv || op == .frem) && (k == .float || k == .bfloat) &&
        fl.any (["fast", "arcp", "afn"].contains ·) then return .none
    if op == .fdiv && k == .float && (isOne a || (isReg a && folds a)) && I.isNarrow b then return .always
    let mut cs : Array Cond := #[]
    if op == .fdiv && k == .half && folds b then cs := cs.push (.lane b .inexactRcp)
    if k == .float then
      let ka := isReg a && folds a; let kb := isReg b && folds b
      if (ka || kb) && folds a && folds b then cs := cs.push (.unflushed op a b)
      else
        if ka then cs := cs.push (.lane b .denormal32)
        if kb then cs := cs.push (.lane a .denormal32)
    if (op == .fadd || op == .fsub) && contractFl fl then
      let srcs := [a, b].filterMap (source 4)
      if srcs.any (·.1) then return .always
      if !srcs.isEmpty then cs := cs.push (.contract (srcs.map (·.2)).toArray k)
    return mk cs ((op == .fadd || op == .fsub) && k != .double)
  let mmName (n : String) : Option String := match parts n with
    | "air" :: fam :: _ => let nm := stripFP fam
      if ["fmin", "fmax", "clamp", "fmin3", "fmax3"].contains nm then some nm else Option.none
    | "llvm" :: b :: _ => if b == "minnum" || b == "maxnum" then some b else Option.none
    | _ => Option.none
  let nest (as : Array Opnd) : Array Cond := Id.run do
    if !(as.any (constFloatZ · |>.isSome)) then return #[]
    let mut cs : Array Cond := #[]
    for v in as do
      if let .reg r := v then if let some (.ext n' _ as') := I.defOf r then if (mmName n').isSome then
        let cs' := (as.filterMap constFloatZ) ++ as'.filterMap constFloatZ
        if as'.any (constFloatZ · |>.isSome) && cs'.any (· == 0) && cs'.any (· == 1) then
          for x in as' do if (constFloat x).isNone then cs := cs.push (.lane x .nanOrZero)
    return cs
  let minmaxRule (nm : String) (as : Array Opnd) : ARule :=
    let n := if nm == "clamp" || nm == "fmin3" || nm == "fmax3" then 3 else 2
    let xs := as.extract 0 n
    let tiesC : Array Cond :=
      if xs.all (fun x => !isReg x || loaded x) && (n == 2 || (xs[0]?).any loaded) then #[] else #[.ties xs]
    if nm == "clamp" && as.size == 3 then
      match constFloat as[1]!, constFloat as[2]! with
      | some lo, some hi =>
        if lo == 0 && hi == 1 then
          let negZero := match as[1]! with | .const v => (lanesOf v).any (fun | .flt k b => Float.neg k b | _ => true) | _ => true
          if negZero then .always else mk (nest as) false
        else mk (tiesC ++ nest as) false
      | _, _ => mk (tiesC ++ nest as) false
    else if ["fmin", "fmax", "fmin3", "fmax3"].contains nm && as.size != n then .none
    else mk (tiesC ++ nest as) false
  let rules := f.code.map fun i => match i.op with
    | .ibin op _ (.int w) a _ =>
      if (op == .udiv || op == .urem) && (w == 32 || w == 64) && !loaded a then .when #[.lane a .udivBig] false else .none
    | .fbin op fl k a b => fbinRule op fl k a b
    | .fneg _ k a => if k == .half then .when #[.lane a .nan] false else .none
    | .fcmp _ fl _ a b =>
      if fl.any (["fast", "ninf"].contains ·) then .when #[.lane a .nonfinite, .lane b .nonfinite] false
      else if fl.any (["nnan", "reassoc", "nsz", "arcp", "contract", "afn"].contains ·) then .when #[.lane a .nan, .lane b .nan] false
      else .none
    | .cast .sitofp _ src dst a _ =>
      if (laneOf src matches .int 64) && (laneOf dst matches .float .half) then .when #[.lane a .halfInf] true else .none
    | .cast .fptrunc _ src dst a _ =>
      if laneOf dst matches .float .half then (if mco I a 4 then .always else .none)
      else if (laneOf src matches .float .float) && (laneOf dst matches .float .bfloat) then
        .when #[.lane a .denormal32, .lane a .nan] false
      else .none
    | .cast .bitcast _ src dst a _ =>
      if ((src matches .ptr ..) && (dst matches .ptr ..)) || src == dst then .none else
      match laneOf src, laneOf dst with
      | .float k, .int w =>
        if w == k.bits && i.dst != 0 && nanTestsOnly f us i.dst k w then .none else .when #[.lane a .nan] false
      | .float _, _ => .when #[.lane a .nan] false
      | _, _ => .none
    | .ext n rty as =>
      if n.startsWith "air.simdgroup_matrix_8x8_multiply_accumulate" then .always else
      let p := parts n; let fam := (p[1]?).getD ""
      let argRule (idx : Nat) (ps : Array Pred) (exact : Bool) (dflt : ARule := .none) : ARule :=
        (as[idx]?.map fun a => .when (ps.map (.lane a)) exact).getD dflt
      match laneOf rty with
      | .int w =>
        if p.head? == some "air" && fam == "mad_sat" && (w == 16 || w == 32) then
          mk ((as.extract 0 2).filterMap fun x => if loaded x then Option.none else some (.lane x .zero)) false
        else if (p.head? == some "air" && fam == "popcount") || (p.head? == some "llvm" && fam == "ctpop") then
          match (as[0]? : Option Opnd) with
          | some x@(.reg _) => if loaded x then .none else .when #[.lane x (.ones (mask w))] false
          | _ => .none
        else .none
      | .float k =>
        if p.head? == some "air" && fam == "convert" then
          let rest := let r := p.drop 2; if r.head? == some "sat" then r.drop 1 else r
          let strip (t : String) : String := if t.startsWith "v" then ((t.drop 1).dropWhile Char.isDigit).toString else t
          match rest.map strip with
          | ["f", "f16", "s", "i64"] => argRule 0 #[.halfInf] true .always
          | ["f", "f16", "u", "i64"] => .when #[] true
          | _ => match p with
            | ["air", "convert", "f", dt, "f", st] =>
              if dt.endsWith "f16" && !dt.endsWith "bf16" && st.endsWith "f32" && (as[0]?).any (mco I · 4) then .always
              else if dt.endsWith "bf16" && st.endsWith "f32" then argRule 0 #[.denormal32, .nan] false
              else .none
            | _ => .none
        else if let some nm := mmName n then minmaxRule nm as
        else if isFrexp n then if k == .double then .always else argRule 0 #[.nonNormal] true .always
        else match p.head?, stripFP fam with
          | some "air", "fabs" | some "air", "fneg" => if k == .half then argRule 0 #[.nan] false else .none
          | some "llvm", _ =>
            if k == .half && fam == "fabs" then argRule 0 #[.nan] false
            else if fam == "copysign" && k != .double then argRule 1 #[.nan] true
            else .none
          | some "air", "fmedian3" => if k == .float && as.size ≥ 3 then .when #[.twoNaN as[0]! as[1]! as[2]!] false else .none
          | some "air", "copysign" => if as.size == 2 && k != .double then argRule 1 #[.nan] true else .none
          | some "air", "fract" => if k == .half then argRule 0 #[.nonfinite] true .always else .none
          | some "air", "sqrt" | some "air", "rsqrt" => if k == .float && (as[0]?).any I.isNarrow then .always else .none
          | _, _ => .none
      | _ => .none
    | _ => .none
  return (rules, folds)

def rules (f : PFn) : Array ARule × (Opnd → Bool) :=
  let (rs, folds) := analyze f
  (rs.map fun
    | .when cs e =>
      if cs.any (fun | .ties _ | .lane _ .inexactRcp | .lane _ .nanOrZero => true | _ => false)
      then .always else .when cs e
    | r => r, folds)

def inexactProduct (k : FKind) (ftz : Bool) (x y : UInt64) : Bool :=
  let fl := ftz && (k == .float || k == .bfloat)
  let d (a : UInt64) : _root_.Float :=
    let b := Float.fpext k .double false a
    _root_.Float.ofBits (if fl && (b >>> 52) &&& 0x7FF < 897 then b &&& 0x8000000000000000 else b)
  let p := d x * d y
  p == p && d (Float.cvtR .double k (Float.rndFor k) p.toBits) != p

def Pred.holds (ftz : Bool) : Pred → Val → Bool
  | .udivBig, .int _ x => udivWrongFrom ≤ x && x < two32
  | .zero, .int _ x => x == 0
  | .ones m, .int _ x => x &&& m == m
  | .halfInf, .int _ v => let m := if v >>> 63 == 1 then 0 - v else v; 65504 < m && m < 65520
  | .denormal32, .flt _ b => ftz && Float.isSub .float b
  | .inexactRcp, .flt k b =>
    let x := Float.toF64 k b
    x != x || (x != 0 && x.abs != 1 / 0 && (x.toBits &&& 0xFFFFFFFFFFFFF != 0 || (k == .half && x.abs < 1.0 / 32768.0)))
  | .nanOrZero, .flt k b => Float.isNaN k b || Float.isZero k (Float.fz32 k ftz b)
  | .nan, .flt k b => Float.isNaN k b
  | .nonfinite, .flt k b => Float.isNaN k b || Float.isInf k b
  | .nonNormal, .flt k b => Float.isInf k b || Float.isNaN k b || Float.isSub k b
  | _, _ => true

def denormal64 (x : _root_.Float) : Bool := x != 0 && x.abs < 1.1754943508222875e-38

private def anyLane (regs : Array Val) (xs : Array Opnd) (p : Array Val → Bool) : Bool :=
  let vs := xs.map fun x => lanesOf (fetch regs x)
  let w := vs.foldl (fun m l => max m l.size) 0
  (List.range w).any fun i => p (vs.map fun l => if l.size == 1 then l[0]! else l.getD i (.poison (.int 1)))

def Cond.holds (ftz : Bool) (regs : Array Val) : Cond → Bool
  | .lane x p => (lanesOf (fetch regs x)).any (p.holds ftz)
  | .contract ps k => ps.any fun (a, b) => match fetch regs a, fetch regs b with
    | .flt _ x, .flt _ y => inexactProduct k ftz x y
    | .vec xs, .vec ys => (xs.zip ys).any fun | (.flt _ x, .flt _ y) => inexactProduct k ftz x y | _ => true
    | _, _ => true
  | .unflushed op a b => ftz &&
    let one : Val → Val → Bool
      | .flt .float x, .flt .float y =>
        let dx := Float.toF64 .float x; let dy := Float.toF64 .float y
        let r : _root_.Float := match op with
          | .fadd => dx + dy | .fsub => dx - dy | .fmul => dx * dy
          | .fdiv => if dy == 0 then 0 else dx / dy | _ => 0
        Float.isSub .float x || Float.isSub .float y || denormal64 r
      | _, _ => true
    match fetch regs a, fetch regs b with
    | .vec xs, .vec ys => (xs.zip ys).any fun (u, v) => one u v
    | u, v => one u v
  | .ties xs => anyLane regs xs fun ls =>
    (List.range ls.size).any fun p => (List.range ls.size).any fun q => p < q &&
      match ls[p]!, ls[q]! with
      | .flt k x, .flt k' y => k == k' && Float.toF64 k (Float.fz32 k ftz x) == Float.toF64 k (Float.fz32 k ftz y) && x != y
      | _, _ => true
  | .twoNaN a b c => anyLane regs #[a, b, c] fun ls =>
    ls.toList.countP (fun | .flt k x => Float.isNaN k x | _ => true) ≥ 2

def approxAt (ftz : Bool) (rs : Array (Array ARule)) (fn pc : Nat) (regs : Array Val) : Option Bool :=
  match (rs.getD fn #[]).getD pc .none with
  | .none => none | .always => some true
  | .when cs exact => if cs.any (·.holds ftz regs) then some true else if exact then some false else none

def withRules (p : Prog) (fast : Bool) : Prog × Array (Array ARule) :=
  let rs := p.fns.map analyze
  if !fast then (p, rs.map (·.1)) else
  let fns := (p.fns.zip rs).map fun (f, (_, folds)) => FastDiv.mark folds f
  ({ p with fns }, (fns.zip rs).map fun (f, (r, _)) =>
    r.mapIdx fun pc a => match ((f.code[pc]?).map (·.op) : Option POp) with
      | some (.fbin .fdiv fl _ _ _) => if fl.contains FastDiv.fastFlag then .none else a
      | _ => a)

end AIRLean.Sem.ApproxRules
