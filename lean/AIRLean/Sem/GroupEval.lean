import AIRLean.Sem.Eval
import AIRLean.Sem.Group
import AIRLean.Sem.MemDefs

/-!
# The evaluator under the threadgroup scheduler

Adapts `AIRLean.Sem.Eval` threads to `AIRLean.Sem.Group`'s `Yield`: thread-private memory (`pm`)
runs locally, while shared loads/stores, `llvm.mem*`, `simdgroup_matrix_8x8_*`, `frexp`/`sincos`,
barriers, collectives, atomics, and fences yield scheduler requests.
-/

namespace AIRLean.Sem.GroupEval
open AIRLean.IR AIRLean.Sem AIRLean.Sem.Group AIRLean.Sem.Eval

/-- Shared-memory value byte codec and generic-pointer provenance hooks. -/
structure Codec where
  size : Ty → Nat
  enc : Ty → Val → R ByteArray
  dec : Ty → ByteArray → R Val
  uninit : Nat → ByteArray → Bool := fun _ _ => false
  ftz : Bool := false
  allocSize : Nat → Option Nat := fun _ => none
  generic : Nat → Bool := fun _ => false
  allocSpace : Nat → Option AddrSpace := fun _ => none

/-- Where a thread stands between scheduler moves. -/
inductive Stage where
  | run
  | cas (l : Loc) (w : Nat) (exp new : ByteArray) (expAt : Val) (ord : IR.Ordering) (scope : Nat) (line : Nat)
  | back (expAt : Loc) (old : ByteArray) (w : Nat) (line : Nat)
  | casF (l : Loc) (k : FKind) (exp new : ByteArray) (expAt : Val) (ord : IR.Ordering) (scope : Nat) (line : Nat)
  | backF (expAt : Loc) (old : ByteArray) (k : FKind) (line : Nat)
  | stores (rest : List (Loc × ByteArray)) (line : Nat)
  | storesRet (rest : List (Loc × ByteArray)) (line : Nat) (ret : Option Val)
  | mload (ety : Ty) (n line : Nat) (rest : List Loc) (got : Array Val)
  | matSync (line : Nat) (nxt : Stage)
  | skip
  | fail (f : Fault) (line : Nat)
  deriving Inhabited

structure Poll where
  line : Nat
  loc : Loc
  val : ByteArray
  count : Nat

def spinReads : Nat := 64
def spinBudget : Nat := 20000

structure Th (P : Type) where
  t : Thread
  pm : P
  stage : Stage := .run
  inactive : Array Nat := #[]
  approx : Array Nat := #[]
  uninit : Array Nat := #[]
  poll : Option Poll := none
  spinning : Bool := false
  spinOff : Bool := false
  stepCap : Option Nat := none
  atomicW : Bool := false
  matSync : Bool := false
  prioAt : Nat → Nat → Nat → Nat := fun _ _ line => line

instance {P : Type} [Inhabited P] : Inhabited (Th P) := ⟨{ t := default, pm := default }⟩

/-! ## Values and bytes -/

def leBytes (n : Nat) (x : UInt64) : ByteArray :=
  ⟨(Array.range n).map fun i => (x >>> (8 * i).toUInt64).toUInt8⟩

def leWord (b : ByteArray) : UInt64 :=
  (List.range b.size).foldr (fun i acc => (acc <<< 8) ||| b[i]!.toUInt64) 0

def dataOf (n : Nat) (b : ByteArray) : ByteArray := if b.size ≤ n then b else b.extract 0 n
def natArg : Option Val → Option Nat | some (.int _ b) => some b.toNat | _ => none

def atomicBytes (w : Nat) : R Nat :=
  if w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64 then pure (w / 8) else throw (.unsupported s!"atomic on i{w}")

def bits (w : Nat) : Val → R UInt64
  | .int w' b => if w' = w then pure b else throw (.unsupported "atomic operand width")
  | _ => throw (.unsupported "atomic operand not an integer")

def fbits (k : FKind) : Val → R UInt64
  | .flt k' b => if k' == k then pure b else throw (.unsupported "atomic operand format")
  | _ => throw (.unsupported "atomic operand not a float")

def word (n : Nat) (b : ByteArray) : UInt64 := leWord (dataOf n b)
def isShared : Val → Bool | .ptr as _ => as != 0 | _ => false

def locOf : Val → R Loc
  | .ptr as ⟨a, off⟩ =>
    if as = 0 then throw (.unsupported "access of private memory as shared memory")
    else if 3 < as then throw (.unsupported s!"address space {as}")
    else if off ≥ 0 then pure ⟨as, a, off.toNat⟩ else throw (.unsupported "negative offset")
  | _ => throw (.unsupported "shared address")

def ordOf : Option Nat → IR.Ordering
  | some 0 => .monotonic | some 1 | some 2 => .acquire
  | some 3 => .release | some 5 => .seq_cst | _ => .acq_rel

/-! ## Collectives -/

def redOf : String → Option RedOp
  | "sum" => some .sum | "product" => some .product | "min" => some .min | "max" => some .max
  | "and" => some .and | "or" => some .or | "xor" => some .xor | _ => none

private def simpleCollOps : List (String × CollKind) :=
  [("any", .any), ("all", .all), ("is_first", .isFirst), ("shuffle", .shuffle),
   ("broadcast", .broadcast), ("shuffle_down", .shuffleDown), ("shuffle_up", .shuffleUp),
   ("shuffle_xor", .shuffleXor), ("shuffle_rotate_down", .rotateDown),
   ("shuffle_rotate_up", .rotateUp), ("broadcast_first", .broadcastFirst)]

def collOf (name : String) (ty : Ty) (consts : Array Bool) (ftz : Bool) : R Coll := do
  let mmaRes : R Coll := match ty with
    | .vec _ (.float k) => pure { kind := .mma k, ftz }
    | _ => throw (.unsupported s!"{name}: result type")
  let mma := "air.simdgroup_matrix_8x8_multiply_accumulate"
  if name == mma || name.startsWith (mma ++ ".") then return ← mmaRes
  let parts := name.splitOn "."
  let fam := parts[1]?.getD ""
  if fam == "simdgroup_matrix_8x8_multiply_accumulate" then return ← mmaRes
  let quad := fam.startsWith "quad_"
  unless quad || fam.startsWith "simd_" do throw (.unsupported s!"collective {name}")
  let op := (fam.drop 5).toString
  let signed := parts[2]? == some "s"
  let width : R Nat := match ty with | .int w => pure w | _ => throw (.unsupported s!"{name}: result type")
  let kind ← match simpleCollOps.lookup op with
    | some k => pure k
    | none => match op with
      | "ballot" => return { kind := .ballot (← width), quad, ftz }
      | "active_threads_mask" => return { kind := .activeMask (← width), quad, ftz }
      | "shuffle_and_fill_up" => pure (.fillUp (consts.getD 1 false))
      | "shuffle_and_fill_down" => pure (.fillDown (consts.getD 1 false))
      | _ => match redOf op with
        | some r => pure (.reduce r signed)
        | none =>
          let incl := op.startsWith "prefix_inclusive_"
          if incl || op.startsWith "prefix_exclusive_" then
            match redOf (op.drop 17).toString with
            | some r => pure (.scan r signed incl) | none => throw (.unsupported s!"collective {name}")
          else throw (.unsupported s!"collective {name}")
  pure { kind, quad, ftz }

/-! ## Atomics -/

def rmw (op : RmwOp) (w : Nat) (o v : UInt64) : R UInt64 :=
  let m := mask w
  match op with
  | .xchg => pure v | .add => pure ((o + v) &&& m) | .sub => pure ((o - v) &&& m)
  | .and => pure (o &&& v) | .nand => pure ((~~~(o &&& v)) &&& m)
  | .or => pure (o ||| v) | .xor => pure (o ^^^ v)
  | .max => pure (if Group.le true w v o then o else v)
  | .min => pure (if Group.le true w o v then o else v)
  | .umax => pure (if v ≤ o then o else v) | .umin => pure (if o ≤ v then o else v)
  | .fadd | .fsub | .fmax | .fmin => throw (.unsupported "float atomic on integers")

def rmwF (op : RmwOp) (k : FKind) (o v : UInt64) : R UInt64 :=
  match op with
  | .xchg => pure v
  | .fadd => pure (Float.binop .add k (k == .float) o v).bits
  | .fsub => pure (Float.binop .sub k (k == .float) o v).bits
  | .fmax | .fmin =>
    let isMax := op == .fmax
    if Float.isNaN k o then pure v else if Float.isNaN k v then pure o
    else if Float.isZero k o && Float.isZero k v then pure (if Float.neg k o == isMax then v else o)
    else pure (if (if isMax then Float.key k v < Float.key k o else Float.key k o < Float.key k v) then o else v)
  | _ => throw (.unsupported s!"float atomic {repr op}")

def airRmwF : String → Option RmwOp
  | "add" => some .fadd | "sub" => some .fsub | "min" => some .fmin | "max" => some .fmax
  | "xchg" => some .xchg | _ => none

def fkindOf : String → Option FKind
  | "f32" => some .float | "f16" => some .half | "bf16" => some .bfloat | "f64" => some .double | _ => none

def vecAtomicTy? (s : String) : Option (Nat × Ty) := do
  if !s.startsWith "v" then none
  let rest := (s.drop 1).toString
  let digits := (rest.takeWhile Char.isDigit).toString
  let n ← digits.toNat?
  if n < 2 then none
  let tail := (rest.drop digits.length).toString
  if let some k := fkindOf tail then
    if n * (k.bits / 8) ≤ 16 then some (n, .float k) else none
  else if tail.startsWith "i" then
    let w ← (tail.drop 1).toString.toNat?
    if (w == 8 || w == 16 || w == 32 || w == 64) && n * (w / 8) ≤ 16 then some (n, .int w) else none
  else none

def airRmw (op : String) (signed : Bool) : Option RmwOp :=
  match op with
  | "xchg" => some .xchg | "add" => some .add | "sub" => some .sub | "and" => some .and
  | "or" => some .or | "xor" => some .xor
  | "min" => some (if signed then .min else .umin) | "max" => some (if signed then .max else .umax)
  | _ => none

private def coherentInfo? (name : String) : Option (Bool × Nat) :=
  if name.startsWith "air.load.system_coherent." then some (false, 3)
  else if name.startsWith "air.load.device_coherent." then some (false, 2)
  else if name.startsWith "air.store.system_coherent." then some (true, 3)
  else if name.startsWith "air.store.device_coherent." then some (true, 2)
  else none

def isCoherentLoad (name : String) : Bool := (coherentInfo? name).any (!·.1)
def isCoherentStore (name : String) : Bool := (coherentInfo? name).any (·.1)
def coherentScope (name : String) : Nat := ((coherentInfo? name).map (·.2)).getD 2

private def scalarValTyOf : Val → Option Ty
  | .int w _ => some (.int w) | .flt k _ => some (.float k)
  | .poison t | .undef t => some t | _ => none

def valTyOf : Val → Option Ty
  | .vec es => do pure (.vec es.size (← scalarValTyOf (← es[0]?)))
  | v => scalarValTyOf v

def atomicWrites : ThreadEvent → Bool
  | .atomic (.air name) .. =>
    if isCoherentLoad name then false else if isCoherentStore name then true
    else (name.splitOn ".")[3]? != some "load"
  | .atomic .. => true
  | _ => false

def atomicFault (e : ThreadEvent) (f : Fault) : Fault :=
  if !atomicWrites e then f else asWrite f
where
  asWrite : Fault → Fault
    | .oob a o n s _ => .oob a o n s true | .nullDeref _ => .nullDeref true
    | .dead a _ => .dead a true | f => f

def faultAt {P M : Type} (y : Yield (Th P) M) (f : Fault) : Fault :=
  match y with | .atomic _ _ _ _ _ _ th _ => if th.atomicW then atomicFault.asWrite f else f | _ => f

/-! ## Threads -/

section
variable {P M : Type} (ops : Ops P) (p : Prog) (cd : Codec)

def noHook : Hook Unit := fun _ _ _ _ => ()
def resumed (th : Th P) (v : Option Val) : Th P := { th with t := resume th.t v, stage := .run }
def failed (th : Th P) (f : Fault) (line : Nat) : Th P := { th with stage := .fail f line }
def got (th : Th P) (line n : Nat) (bs : ByteArray) : Th P :=
  if cd.uninit n bs then { th with uninit := th.uninit.push line } else th

def answer (th : Th P) (ty : Ty) (line : Nat) (bs : ByteArray) : Th P :=
  let th := got cd th line (cd.size ty) bs
  match cd.dec ty bs with | .ok v => resumed th (some v) | .error f => failed th f line

def stateLoc (l : Loc) : Loc := { l with space := l.space + 4 }

def storesOf (l : Loc) (n : Nat) (bs : ByteArray) : List (Loc × ByteArray) :=
  if n < bs.size then [(l, bs.extract 0 n), (stateLoc l, bs.extract n bs.size)] else [(l, bs)]

def storeOf (l : Loc) (n : Nat) (bs : ByteArray) : R (List (Loc × ByteArray)) :=
  if n < bs.size && l.space != 3 then throw (.poisonUse "a value stored to device memory")
  else pure (storesOf l n bs)

private abbrev storesYWith (mkStage : List (Loc × ByteArray) → Stage) (th : Th P) (line : Nat)
    (ret : Option Val) : List (Loc × ByteArray) → Yield (Th P) M ⊕ Th P
  | [] => .inr (resumed { th with matSync := false } ret)
  | ss =>
    if th.matSync then
      .inl (.coll line (th.prioAt th.t.fn th.t.pc line) { kind := .sync } Group.matSyncArgs th fun th _ => { th with matSync := false, stage := mkStage ss })
    else match ss with
      | [(l, bs)] => .inl (.store l bs line (resumed th ret))
      | (l, bs) :: rest => .inl (.store l bs line { th with stage := mkStage rest })
      | [] => .inr (resumed th ret)

def storesY (th : Th P) (line : Nat) : List (Loc × ByteArray) → Yield (Th P) M ⊕ Th P :=
  storesYWith (Stage.stores · line) th line none

def storesYRet (th : Th P) (line : Nat) (ret : Option Val) : List (Loc × ByteArray) → Yield (Th P) M ⊕ Th P :=
  storesYWith (Stage.storesRet · line ret) th line ret

def offsetPtr (p : Val) (d : Int) : Val :=
  match p with | .ptr as q => .ptr as ⟨q.alloc, q.off + d⟩ | v => v

def withOut (th : Th P) (line : Nat) (o : Out) : Th P :=
  { th with inactive := if o.inactive then th.inactive.push line else th.inactive,
            approx := if o.approx then th.approx.push line else th.approx }

def bytesTy (n : Nat) : Ty := .arr n (.int 8)

def sharedPtr (v : Val) : Bool :=
  match v with
  | .ptr as q => if cd.generic q.alloc || (cd.allocSpace q.alloc).isSome then true else as != 0 && as != 4
  | _ => false

def locAt (p : Val) (n : Nat) (w : Bool) : R Loc := match p with
  | .ptr as ⟨a, off⟩ =>
    let sp := if as == 0 || 3 < as then (cd.allocSpace a).getD as else as
    if off < 0 && -(2 ^ 39 : Int) < off && (0 < sp || sharedPtr cd p) && sp ≤ 3 && a ≠ 0 then
      match cd.allocSize a with | some s => throw (.oob a off n s w) | none => locOf (.ptr sp ⟨a, off⟩)
    else if sp == 0 && sharedPtr cd p && 0 ≤ off then pure ⟨0, a, off.toNat⟩
    else locOf (.ptr sp ⟨a, off⟩)
  | _ => locOf p

private abbrev writeBackVal (th : Th P) (expAt : Val) (old : ByteArray) (n : Nat) (ty : Ty)
    (mkVal : UInt64 → Val) (mkStage : Loc → Stage) (line : Nat) : Th P :=
  if sharedPtr cd expAt then
    match locAt cd expAt n true with | .ok l => { th with stage := mkStage l } | .error f => failed th f line
  else
    let v := mkVal (leWord old)
    match ops.store th.pm ty v expAt none with
    | .ok pm => resumed { th with pm } (some v) | .error f => failed th f line

private abbrev casValY (th : Th P) (l : Loc) (n : Nat) (same : ByteArray → Bool) (newBytes : ByteArray)
    (ord : IR.Ordering) (sc line : Nat) (mkVal : UInt64 → Val)
    (onFail : Th P → ByteArray → Th P) : Yield (Th P) M :=
  .atomic l n (fun old => if same old then some newBytes else none) ord sc line th
    fun th old => if same old then resumed th (some (mkVal (word n old))) else onFail th (dataOf n old)

def writeBack (th : Th P) (expAt : Val) (old : ByteArray) (w : Nat) (line : Nat) : Th P :=
  writeBackVal ops cd th expAt old (w / 8) (.int w) (.int w) (fun l => .back l old w line) line

def casY (th : Th P) (l : Loc) (w : Nat) (exp new : ByteArray) (expAt : Val) (ord : IR.Ordering)
    (sc line : Nat) : Yield (Th P) M :=
  let n := w / 8
  casValY th l n (fun old => (dataOf n old).data == (dataOf n exp).data) new ord sc line (.int w)
    fun th d => writeBack ops cd th expAt d w line

def writeBackF (th : Th P) (expAt : Val) (old : ByteArray) (k : FKind) (line : Nat) : Th P :=
  writeBackVal ops cd th expAt old (k.bits / 8) (.float k) (.flt k) (fun l => .backF l old k line) line

def casFY (th : Th P) (k : FKind) (l : Loc) (e nv : UInt64) (expAt : Val) (ord : IR.Ordering)
    (sc line : Nat) : Yield (Th P) M :=
  let n := k.bits / 8
  casValY th l n (fun old => word n old == e) (leBytes n nv) ord sc line (.flt k)
    fun th d => writeBackF ops cd th expAt d k line

def polled (th : Th P) (l : Loc) (old : ByteArray) (line : Nat) : Th P :=
  if th.spinOff then th else
  match th.poll with
  | some r =>
    if r.line == line && r.loc == l && r.val.data == old.data then
      if r.count + 1 ≥ spinReads then { th with poll := some { r with count := 0 }, spinning := true }
      else { th with poll := some { r with count := r.count + 1 } }
    else { th with poll := some ⟨line, l, old, 1⟩ }
  | none => { th with poll := some ⟨line, l, old, 1⟩ }

def pollY : Yield (Th P) M → Yield (Th P) M
  | .atomic l n upd ord sc line th k =>
    .atomic l n upd ord sc line th fun th old =>
      let same := match upd old with | none => true | some nw => nw.data == old.data
      k (if same then polled th l old line else th) old
  | y => y

private abbrev scalarRmwY (th : Th P) (ptr : Val) (bitW : Nat) (getBits : Val → R UInt64)
    (mkVal : UInt64 → Val) (step : UInt64 → UInt64 → R UInt64) (ord : IR.Ordering)
    (vals : Array Val) (line : Nat) : R (Yield (Th P) M) := do
  let n ← atomicBytes bitW
  let l ← locAt cd ptr n true
  let v ← getBits (vals[0]?.getD default)
  discard <| step 0 v
  pure (.atomic l n (fun old => (step (word n old) v).toOption.map (leBytes n)) ord 3
    line th fun th old => resumed th (some (mkVal (word n old))))

private abbrev scalarCmpxchgY (th : Th P) (ptr : Val) (bitW : Nat) (getBits : Val → R UInt64)
    (mkVal : UInt64 → Val) (succ : IR.Ordering) (cv nvVal : Val) (line : Nat) : R (Yield (Th P) M) := do
  let n ← atomicBytes bitW
  let l ← locAt cd ptr n true
  let (c, nv) := (← getBits cv, ← getBits nvVal)
  pure (.atomic l n (fun old => if word n old == c then some (leBytes n nv) else none) succ 3
    line th fun th old => resumed th (some (.agg #[mkVal (word n old),
      .int 1 (if word n old == c then 1 else 0)])))

private abbrev ordAt (vals : Array Val) (i : Nat) : IR.Ordering := ordOf (natArg vals[i]?)
private abbrev scopeAt (vals : Array Val) (i : Nat) : Nat := (natArg vals[i]?).getD 2

private abbrev airScalarAtomicY (th : Th P) (name op : String) (ty elemTy : Ty) (ptr : Val)
    (vals : Array Val) (bitW : Nat) (getBits : Val → R UInt64) (mkVal : UInt64 → Val)
    (rmwOp : Option RmwOp) (step : RmwOp → UInt64 → UInt64 → R UInt64)
    (mkStage : Loc → ByteArray → ByteArray → Val → IR.Ordering → Nat → Stage)
    (mkPrivCas : Loc → UInt64 → UInt64 → Val → IR.Ordering → Nat → Yield (Th P) M)
    (line : Nat) : R (Yield (Th P) M) := do
  let n ← atomicBytes bitW
  let l ← locAt cd ptr n (op != "load")
  match op with
  | "load" => pure (.atomic l n (fun _ => none) (ordAt vals 0) (scopeAt vals 1) line th
      fun th old => resumed th (some (mkVal (word n old))))
  | "store" =>
    let v ← getBits (vals[0]?.getD default)
    pure (.atomic l n (fun _ => some (leBytes n v)) (ordAt vals 1) (scopeAt vals 2) line th fun th _ => resumed th none)
  | "cmpxchg" =>
    let (expAt, nv) := (vals[0]?.getD default, ← getBits (vals[1]?.getD default))
    if sharedPtr cd expAt then
      pure (.load (← locAt cd expAt n false) n line th fun th exp =>
        { GroupEval.got cd th line n exp with stage := mkStage l exp (leBytes n nv) expAt (ordAt vals 2) (scopeAt vals 4) })
    else
      pure (mkPrivCas l (← getBits (← ops.load th.pm elemTy expAt none)) nv expAt (ordAt vals 2) (scopeAt vals 4))
  | _ =>
    let some o := rmwOp | throw (.unsupported s!"{name}")
    let v ← getBits (vals[0]?.getD default)
    pure (.atomic l n (fun old => (step o (word n old) v).toOption.map (leBytes n))
      (ordAt vals 1) (scopeAt vals 2) line th fun th old =>
        resumed th (if ty matches .void then none else some (mkVal (word n old))))

def atomicY (th : Th P) (op : AtomicOp) (ty : Ty) (ptr : Val) (vals : Array Val) (line : Nat) :
    R (Yield (Th P) M) := do
  let locN (n : Nat) (w : Bool) : R Loc := locAt cd ptr n w
  match op with
  | .rmw o ord => match ty with
    | .float k => scalarRmwY cd th ptr k.bits (fbits k) (.flt k) (rmwF o k) ord vals line
    | .int w => scalarRmwY cd th ptr w (bits w) (.int w) (rmw o w) ord vals line
    | _ => throw (.unsupported "atomicrmw type")
  | .cmpxchg succ _ _ =>
    let some cv := vals[0]? | throw (.unsupported "cmpxchg operands")
    let nvVal := vals[1]?.getD default
    match cv with
    | .poison _ => throw (.poisonUse "cmpxchg compare operand")
    | .int w _ => scalarCmpxchgY cd th ptr w (bits w) (.int w) succ cv nvVal line
    | .flt k _ => scalarCmpxchgY cd th ptr k.bits (fbits k) (.flt k) succ cv nvVal line
    | _ => throw (.unsupported "cmpxchg operand")
  | .air name =>
    if isCoherentLoad name then
      let n := cd.size ty
      if n == 0 then throw (.unsupported s!"{name}")
      return .atomic (← locN n false) n (fun _ => none) .monotonic (coherentScope name) line th fun th old => answer cd th ty line old
    if isCoherentStore name then
      let v := vals[0]?.getD default
      let some vty := valTyOf v | throw (.unsupported s!"{name}")
      let n := cd.size vty
      if n == 0 then throw (.unsupported s!"{name}")
      let (l, raw) := (← locN n true, ← cd.enc vty v)
      if raw.size != n then throw (.unsupported s!"{name}: poison store")
      return .atomic l n (fun _ => some raw) .monotonic (coherentScope name) line th fun th _ => resumed th none
    let parts := name.splitOn "."
    let (tyS, op, signed) := (parts.getLastD "", parts[3]?.getD "", (parts.drop 4).dropLast.contains "s")
    if let some k := fkindOf tyS then
      return ← airScalarAtomicY ops cd th name op ty (.float k) ptr vals k.bits (fbits k) (.flt k)
        (airRmwF op) (fun o => rmwF o k) (fun l exp nv expAt ord sc => .casF l k exp nv expAt ord sc line)
        (fun l e nv expAt ord sc => casFY ops cd th k l e nv expAt ord sc line) line
    if let some (vn, ety) := vecAtomicTy? tyS then
      let eb := match ety with | .float k => k.bits / 8 | .int w => w / 8 | _ => 0
      let (n, l) := (vn * eb, ← locN (vn * eb) (op != "load"))
      let decVec (old : ByteArray) : Val := .vec ((Array.range vn).map fun i =>
        let lane := leWord (old.extract (i * eb) ((i + 1) * eb))
        match ety with | .float k => .flt k lane | .int w => .int w lane | _ => .undef ety)
      let encVec (es : Array UInt64) : ByteArray := es.foldl (fun acc x => acc ++ leBytes eb x) ByteArray.empty
      let readVecBits : R (Array UInt64) := do
        let .vec xs := vals[0]?.getD default | throw (.unsupported s!"{name}: vector operand")
        if xs.size != vn then throw (.unsupported s!"{name}: vector length")
        xs.mapM fun x => match ety with
          | .float k => fbits k x | .int w => bits w x | _ => throw (.unsupported s!"{name}")
      match op with
      | "load" => return (.atomic l n (fun _ => none) (ordAt vals 0) (scopeAt vals 1) line th
          fun th old => resumed th (some (decVec (dataOf n old))))
      | "store" =>
        let bs ← readVecBits
        return (.atomic l n (fun _ => some (encVec bs)) (ordAt vals 1) (scopeAt vals 2)
          line th fun th _ => resumed th none)
      | _ =>
        let bs ← readVecBits
        let updLane (o v : UInt64) : Option UInt64 := match ety with
          | .float k => (airRmwF op).bind fun ro => (rmwF ro k o v).toOption
          | .int w => (airRmw op signed).bind fun ro => (rmw ro w o v).toOption
          | _ => none
        if (updLane 0 0).isNone then throw (.unsupported s!"{name}")
        return (.atomic l n (fun old =>
            let d := dataOf n old
            ((Array.range vn).mapM fun i => updLane (leWord (d.extract (i * eb) ((i + 1) * eb))) bs[i]!).map encVec)
          (ordAt vals 1) (scopeAt vals 2) line th fun th old =>
            resumed th (if ty matches .void then none else some (decVec (dataOf n old))))
    unless tyS.startsWith "i" do throw (.unsupported s!"{name}")
    let some w := (tyS.drop 1).toString.toNat? | throw (.unsupported s!"{name}")
    airScalarAtomicY ops cd th name op ty (.int w) ptr vals w (bits w) (.int w)
      (airRmw op signed) (fun o => rmw o w) (fun l exp nv expAt ord sc => .cas l w exp nv expAt ord sc line)
      (fun l e nv expAt ord sc => casY ops cd th l w (leBytes (w / 8) e) (leBytes (w / 8) nv) expAt ord sc line) line

def frexpScalar (k : FKind) (x : UInt64) : UInt64 × UInt64 :=
  if Float.isNaN k x || Float.isInf k x || Float.isZero k x then (x, 0) else
  let m := Float.mant k x; let t : Int := m.log2.toNat + 1
  (Float.roundE k (Float.neg k x) m (-t) false, Float.intBits 32 (Float.expo k x + t))

private abbrev evalFloatOutPair (name : String) (rty : Ty) (x : Val)
    (outElemTy : FKind → Ty) (one : FKind → UInt64 → R (Val × Val)) : R (Val × Ty × Val) :=
  match rty, x with
  | .float k, .flt k' b =>
    if k != k' then throw (.unsupported name) else do let (a, c) ← one k b; pure (a, outElemTy k, c)
  | .vec n (.float k), .vec xs =>
    if xs.size != n then throw (.unsupported s!"{name}: operands") else do
    let pairs ← xs.mapM fun
      | .flt k' b => if k == k' then one k b else throw (.unsupported name)
      | _ => throw (.unsupported s!"{name}: operands")
    pure (.vec (pairs.map (·.1)), .vec n (outElemTy k), .vec (pairs.map (·.2)))
  | _, _ => throw (.unsupported s!"{name}: operands")

def frexpVal (name : String) (rty : Ty) (x : Val) : R (Val × Ty × Val) :=
  evalFloatOutPair name rty x (fun _ => .int 32) fun k b =>
    let (mv, e) := frexpScalar k b; pure (.flt k mv, .int 32 e)

def sincosVal (ftz : Bool) (name : String) (rty : Ty) (x : Val) : R (Val × Ty × Val) :=
  evalFloatOutPair name rty x Ty.float fun k b => do
    let some rs := Float.airFloat "sin" k ftz #[b] | throw (.unsupported name)
    let some rc := Float.airFloat "cos" k ftz #[b] | throw (.unsupported name)
    pure (.flt k rs.bits, .flt k rc.bits)

private abbrev memIntrLoc (cd : Codec) (v : Val) : R Loc := match v with
  | .ptr as ⟨a, off⟩ =>
    let sp := if as == 0 || 3 < as then (cd.allocSpace a).getD as else as
    if sp == 0 && cd.generic a && 0 ≤ off then pure ⟨0, a, off.toNat⟩ else locOf (.ptr sp ⟨a, off⟩)
  | _ => locOf v

def isTexIntrinsic (name : String) : Bool :=
  name.startsWith "air.read_texture_" || name.startsWith "air.write_texture_" ||
  name.startsWith "air.sample_texture_" || name.startsWith "air.gather_texture_" ||
  name.startsWith "air.read_depth_" || name.startsWith "air.sample_depth_" ||
  name.startsWith "air.sample_compare_depth_" || name.startsWith "air.gather_depth_" ||
  name.startsWith "air.gather_compare_depth_" ||
  name.startsWith "air.is_null_texture_" || name.startsWith "air.is_null_depth_" ||
  name.startsWith "air.fence_texture_" || name.startsWith "air.fence_depth_" ||
  name.startsWith "air.get_width_texture_" || name.startsWith "air.get_height_texture_" ||
  name.startsWith "air.get_depth_texture_" || name.startsWith "air.get_array_size_texture_" ||
  name.startsWith "air.get_num_mip_levels_texture_" || name.startsWith "air.get_num_samples_texture_" ||
  name.startsWith "air.get_width_depth_" || name.startsWith "air.get_height_depth_" ||
  name.startsWith "air.get_array_size_depth_" || name.startsWith "air.get_num_mip_levels_depth_" ||
  name.startsWith "air.get_num_samples_depth_"

private def zeroValOf : Nat → Ty → Option Val
  | 0, _ => none
  | fuel + 1, t => match t with
    | .int w => if w ≤ 64 then some (.int w 0) else if w ≤ 128 then some (.wide w 0 0) else none
    | .float k => some (.flt k 0)
    | .ptr _ as => some (.ptr as Ptr.null)
    | .vec n e => (zeroValOf fuel e).map fun v => .vec (Array.replicate n v)
    | .arr n e => (zeroValOf fuel e).map fun v => .agg (Array.replicate n v)
    | .struct fs _ => (fs.mapM (zeroValOf fuel)).map fun vs => .agg vs.toArray
    | _ => none

private def isIbCoordVal : Val → Bool
  | .vec es => es.size == 2 && match es[0]?, es[1]? with
    | some (Val.int w1 _), some (Val.int w2 _) => (w1 == 16 || w1 == 32) && w1 == w2
    | _, _ => false
  | _ => false

private def ibCoordIdx? (args : Array Val) : Option Nat :=
  (List.range args.size).find? fun i => isIbCoordVal (args[i]!)

private def ibCoord (ctx : ThreadCtx) (args : Array Val) : Nat × Nat :=
  match ibCoordIdx? args with
  | some idx => match args[idx]! with
    | .vec es => match es[0]?, es[1]? with
      | some (Val.int _ x), some (Val.int _ y) => (x.toNat, y.toNat)
      | _, _ => (ctx.lid.x, ctx.lid.y)
    | _ => (ctx.lid.x, ctx.lid.y)
  | none => (ctx.lid.x, ctx.lid.y)

private def ibPixelStride (cd : Codec) (alloc : Nat) (ctx : ThreadCtx) (elemTy? : Option Ty) : Nat :=
  let tileW := max 1 ctx.dispatchTsz.x
  let tileH := max 1 ctx.dispatchTsz.y
  let pixels := max 1 (tileW * tileH * max 1 ctx.dispatchTsz.z)
  let allocStride := match cd.allocSize alloc with
    | some sz => if sz ≥ pixels then sz / pixels else 0
    | none => 0
  match elemTy? with
  | some (.int 8) | some .void | none =>
    if allocStride > 0 then allocStride else 64
  | some pt =>
    let sz := cd.size pt
    if sz > 0 then sz else if allocStride > 0 then allocStride else 64

private def parseIbElemTok (tok : String) : Option Ty :=
  let parseScalar (s : String) : Option Ty :=
    if s == "f32" then some (.float .float)
    else if s == "f16" then some (.float .half)
    else if s == "bf16" then some (.float .bfloat)
    else if s == "f64" then some (.float .double)
    else if s.startsWith "i" || s.startsWith "u" || s.startsWith "s" then
      ((s.drop 1).toString.toNat?).bind fun w =>
        if w == 8 || w == 16 || w == 32 || w == 64 then some (.int w) else none
    else none
  if tok.startsWith "v" then
    let rest := (tok.drop 1).toString
    let digs := (rest.takeWhile Char.isDigit).toString
    digs.toNat?.bind fun n =>
      if n ≥ 2 && n ≤ 4 then (parseScalar (rest.drop digs.length).toString).map (.vec n) else none
  else parseScalar tok

private def ibCoordFrom (ctx : ThreadCtx) (args : Array Val) (start : Nat := 0) : Nat × Nat :=
  let slice := if start < args.size then args.extract start args.size else #[]
  ibCoord ctx slice

private def ibStoreDataVal? (name : String) (args : Array Val) : Option (Val × Ty) := do
  let _ ← match args[0]? with | some (.ptr ..) => some () | _ => none
  let v ← args[1]?
  match v with
  | .ptr .. => none
  | _ =>
    let vty ← valTyOf v
    let wantTy? := (name.splitOn ".").drop 3 |>.findSome? parseIbElemTok
    match wantTy? with
    | some wt => if vty == wt then some (v, vty) else none
    | none => some (v, vty)

def callY (th : Th P) (name : String) (ty : Ty) (args : Array Val) (line : Nat) :
    R (Yield (Th P) M ⊕ Th P) := do
  let pre (s : String) := name.startsWith s
  if pre "llvm.lifetime" || pre "llvm.experimental.noalias" then return .inr (resumed th none)
  let lane := th.t.ctx.tidx % SIMD
  if pre "air.simdgroup_matrix_8x8_load" then
    let .vec n ety := ty | throw (.unsupported s!"{name}: result type")
    let (p, (d0, d1)) := (args[0]?.getD default, ← matOffsets lane (cd.size ety) (args.extract 1 args.size))
    let ls ← [d0, d1].mapM fun d => locAt cd (offsetPtr p d) (cd.size ety) false
    return .inr { th with stage := .matSync line (.mload ety n line ls #[]) }
  if pre "air.simdgroup_matrix_8x8_store" then
    let .vec es := args[0]?.getD default | throw (.unsupported s!"{name}: value")
    let some ety := es[0]? >>= leafTy | throw (.unsupported s!"{name}: value")
    let (p, (d0, d1)) := (args[1]?.getD default, ← matOffsets lane (cd.size ety) (args.extract 2 args.size))
    let mut ss := []
    for (d, k) in [(d0, 0), (d1, 1)] do
      ss := ss ++ (← storeOf (← locAt cd (offsetPtr p d) (cd.size ety) true) (cd.size ety) (← cd.enc ety (es.getD k default)))
    if ss.isEmpty then return .inr (resumed th none)
    return .inr { th with stage := .matSync line (.stores ss line) }
  if isTexIntrinsic name then
    if ty == .void then return .inr (resumed th none)
    let some z := zeroValOf 16 ty | throw (.unsupported s!"{name}: return type")
    return .inr (resumed { th with approx := th.approx.push line } (some z))
  if pre "air.get_imageblock_width" || pre "air.get_imageblock_height" || pre "air.get_imageblock_samples" then
    let v := if pre "air.get_imageblock_width" then th.t.ctx.dispatchTsz.x
      else if pre "air.get_imageblock_height" then th.t.ctx.dispatchTsz.y else 1
    match ty with
    | .int w => return .inr (resumed th (some (.int w (UInt64.ofNat v &&& mask w))))
    | _ => throw (.unsupported s!"{name}: return type")
  if name == "air.imageblock_data" || pre "air.imageblock_data." then
    let some (.ptr _ q) := args.find? (· matches .ptr ..) | throw (.unsupported s!"{name}: pointer")
    let (x, y) := ibCoord th.t.ctx args
    let tileW := max 1 th.t.ctx.dispatchTsz.x
    let elemTy? := match ty with | .ptr pt _ => some pt | _ => none
    let stride := ibPixelStride cd q.alloc th.t.ctx elemTy?
    return .inr (resumed th (some (.ptr 3 ⟨q.alloc, q.off + ((y * tileW + x) * stride : Nat)⟩)))
  if pre "air.load.implicit_imageblock." then
    let some (.ptr _ q) := args.find? (· matches .ptr ..) |
      match zeroValOf 16 ty with
      | some z => return .inr (resumed { th with approx := th.approx.push line } (some z))
      | none => throw (.unsupported s!"{name}: return type")
    let n := cd.size ty
    if n == 0 then
      match zeroValOf 16 ty with
      | some z => return .inr (resumed { th with approx := th.approx.push line } (some z))
      | none => throw (.unsupported s!"{name}: return type")
    let (x, y) := ibCoord th.t.ctx args
    let tileW := max 1 th.t.ctx.dispatchTsz.x
    let stride := max n (ibPixelStride cd q.alloc th.t.ctx none)
    let l ← locAt cd (.ptr 3 ⟨q.alloc, q.off + ((y * tileW + x) * stride : Nat)⟩) n false
    return .inl (.load l n line th fun th => answer cd th ty line)
  if pre "air.store.implicit_imageblock." then
    let some (.ptr _ q) := (args[0]? : Option Val) | throw (.unsupported s!"{name}: pointer operand")
    let some (v, vty) := ibStoreDataVal? name args | throw (.unsupported s!"{name}: data operand mismatch")
    let n := cd.size vty
    if n == 0 then return .inr (resumed th none)
    let (x, y) := ibCoordFrom th.t.ctx args 2
    let tileW := max 1 th.t.ctx.dispatchTsz.x
    let stride := max n (ibPixelStride cd q.alloc th.t.ctx none)
    let l ← locAt cd (.ptr 3 ⟨q.alloc, q.off + ((y * tileW + x) * stride : Nat)⟩) n true
    return storesY th line (← storeOf l n (← cd.enc vty v))
  let storeOut (res : Val × Ty × Val) : R (Yield (Th P) M ⊕ Th P) := do
    let (rv, oty, ov) := res
    pure (storesYRet th line (some rv) (← storeOf (← locAt cd (args.getD 1 default) (cd.size oty) true) (cd.size oty) (← cd.enc oty ov)))
  if pre "air.frexp" || pre "___metal_frexp_" then return ← storeOut (← frexpVal name ty (args.getD 0 default))
  if pre "air.sincos." || pre "air.fast_sincos." || pre "air.precise_sincos." then
    return ← storeOut (← sincosVal cd.ftz name ty (args.getD 0 default))
  unless pre "llvm.memcpy" || pre "llvm.memmove" || pre "llvm.memset" do
    throw (.unsupported s!"{name} with a shared pointer")
  let n ← match (args[2]? : Option Val) with
    | some (.int _ b) => pure b.toNat
    | some (.poison _) => throw (.poisonUse "memory intrinsic length")
    | _ => throw (.unsupported s!"{name}: length")
  if n = 0 then return .inr (resumed th none)
  let (dst, src) := (args[0]?.getD default, args[1]?.getD default)
  if dst matches .poison _ then throw (.poisonUse "memory intrinsic pointer")
  let loc := memIntrLoc cd
  if pre "llvm.memset" then
    match src with
    | .int 8 c => return .inl (.store (← loc dst) ⟨Array.replicate n c.toUInt8⟩ line (resumed th none))
    | .poison _ => return storesY th line (storesOf (← loc dst) n (⟨Array.replicate n 0⟩ ++ ⟨Array.replicate n stPoison⟩))
    | _ => throw (.unsupported s!"{name}: fill byte")
  if src matches .poison _ then throw (.poisonUse "memory intrinsic pointer")
  match sharedPtr cd dst, sharedPtr cd src with
  | true, true =>
    let ld ← loc dst
    return .inl (.load (← loc src) n line th fun th bs => { th with stage := .stores (storesOf ld n bs) line })
  | true, false =>
    let bs ← cd.enc (bytesTy n) (← ops.load th.pm (bytesTy n) src none)
    return storesY th line (storesOf (← loc dst) n bs)
  | _, _ =>
    return .inl (.load (← loc src) n line th fun th bs =>
      match cd.dec (bytesTy n) bs >>= fun v => ops.store th.pm (bytesTy n) v dst none with
      | .ok pm => resumed { th with pm } none | .error f => failed th f line)

def memcpyLocOverlap (ld ls : Loc) (n : Nat) : Bool :=
  ld.alloc != 0 && ld.alloc == ls.alloc && n > 0 && ld.off < ls.off + n && ls.off < ld.off + n

def checkMemcpyOverlap (canon : Loc → Nat → Loc) (cd : Codec) (name : String) (args : Array Val) : R Unit := do
  if !name.startsWith "llvm.memcpy" then return ()
  let some n := natArg args[2]? | return ()
  if n = 0 then return ()
  let (dst, src) := (args[0]?.getD default, args[1]?.getD default)
  if !(sharedPtr cd dst && sharedPtr cd src) then return ()
  match (memIntrLoc cd dst).toOption, (memIntrLoc cd src).toOption with
  | some ld, some ls =>
    if memcpyLocOverlap (canon ld n) (canon ls n) n then throw (.poisonUse "overlapping llvm.memcpy")
  | _, _ => return ()

theorem memcpyLocOverlap_disjoint {ld ls : Loc} {n : Nat}
    (h : ld.alloc ≠ ls.alloc ∨ n = 0 ∨ ld.off + n ≤ ls.off ∨ ls.off + n ≤ ld.off) :
    memcpyLocOverlap ld ls n = false := by
  unfold memcpyLocOverlap
  rcases h with h | h | h | h
  · simp [h]
  · simp [h]
  · simp [show ¬ ls.off < ld.off + n by omega]
  · simp [show ¬ ld.off < ls.off + n by omega]

theorem checkMemcpyOverlap_memmove_ok (canon : Loc → Nat → Loc) (cd : Codec) (name : String)
    (args : Array Val) (h : name.startsWith "llvm.memcpy" = false) :
    checkMemcpyOverlap canon cd name args = .ok () := by
  simp [checkMemcpyOverlap, h, pure, Except.pure]

theorem checkMemcpyOverlap_zero_ok (canon : Loc → Nat → Loc) (cd : Codec) (name : String)
    (args : Array Val) (h : natArg args[2]? = some 0) :
    checkMemcpyOverlap canon cd name args = .ok () := by
  unfold checkMemcpyOverlap; split
  · rfl
  · simp [h, pure, Except.pure]

def request (th : Th P) (e : ThreadEvent) : Yield (Th P) M ⊕ Th P :=
  let lift (line : Nat) (r : R (Yield (Th P) M)) : Yield (Th P) M ⊕ Th P :=
    match r with | .ok y => .inl y | .error f => .inl (.fault f line th)
  match e with
  | .load ty ptr _ line =>
    lift line do pure (.load (← locAt cd ptr (cd.size ty) false) (cd.size ty) line th fun th => answer cd th ty line)
  | .store ty v ptr _ line =>
    match locAt cd ptr (cd.size ty) true >>= fun l => cd.enc ty v >>= storeOf l (cd.size ty) with
    | .ok ss => storesY th line ss | .error f => .inl (.fault f line th)
  | .call name ty args line => match callY ops cd th name ty args line with
    | .ok r => r | .error f => .inl (.fault f line th)
  | .barrier false args prio line => .inl (.barrier line prio ((natArg args[0]?).getD 3) (resumed th none))
  | .barrier true _ prio line => .inl (.coll line prio { kind := .sync } #[] th fun th _ => resumed th none)
  | .simd op ty args consts prio line => lift line do
    pure (.coll line prio (← collOf op ty consts cd.ftz) args th fun th o =>
      withOut (resumed th (if ty == .void then none else some o.val)) line o)
  | .atomic op ty ptr vals line =>
    let store := match op with
      | .air name => isCoherentStore name || (name.splitOn ".")[3]? == some "store" | _ => false
    let th : Th P := { th with atomicW := atomicWrites e }
    match atomicY ops cd th op ty ptr vals line with
    | .ok y => .inl (if store then y else pollY y)
    | .error f => .inl (.fault (atomicFault e f) line th)
  | .fence (some ord) _ _ => .inl (.fence 3 ord 3 (resumed th none))
  | .fence none args _ => match natArg args[0]?, natArg args[1]?, natArg args[2]? with
    | some fl, some o, some sc => .inl (.fence fl (ordOf (some o)) sc (resumed th none))
    | _, _, _ => .inl (.fence 0 .acq_rel 2 (resumed th none))
  | .done _ => .inl (.done th)
  | .fault f line => .inl (.fault f line th)

def next (cap : Nat) : Th P → Yield (Th P) M := go { p with yieldShared := true } (cap + 1)
where
  go (q : Prog) : Nat → Th P → Yield (Th P) M
    | 0, th => .fault .budget 0 th
    | k + 1, th =>
      if th.spinning then
        match th.poll with
        | some r => .spin r.loc r.val r.line { th with spinning := false }
        | none => .fault (.unsupported "spin without a poll") 0 th
      else match th.stage with
      | .run =>
        let ⟨t, pm, st, ina, apx, un, pl, sp, off, sc, aw, ms, pa⟩ := th
        let lim := match sc with | some c => min c cap | none => cap
        let (e, t, pm, _) := runEvent ops q noHook (lim - t.steps) t pm ()
        match request ops cd ⟨t, pm, st, ina, apx, un, pl, sp, off, sc, aw, ms, pa⟩ e with
        | .inl y => y | .inr th' => go q k th'
      | .cas l w exp new expAt ord sc line => pollY (casY ops cd th l w exp new expAt ord sc line)
      | .back expAt old w line => .store expAt old line (resumed th (some (.int w (leWord old))))
      | .casF l k exp new expAt ord sc line => pollY (casFY ops cd th k l (leWord (dataOf (k.bits / 8) exp)) (leWord new) expAt ord sc line)
      | .backF expAt old k line => .store expAt old line (resumed th (some (.flt k (leWord old))))
      | .stores ss line => match storesY th line ss with | .inl y => y | .inr th' => go q k th'
      | .storesRet ss line ret => match storesYRet th line ret ss with | .inl y => y | .inr th' => go q k th'
      | .mload ety n line ls got => match ls with
        | l :: rest => .load l (cd.size ety) line th fun th bs =>
          let th := GroupEval.got cd th line (cd.size ety) bs
          match cd.dec ety bs with
          | .ok v => { th with stage := .mload ety n line rest (got.push v) } | .error f => failed th f line
        | [] => go q k (resumed th (some (.vec (got ++ Array.replicate (n - got.size) (.undef ety)))))
      | .matSync line nxt =>
        .coll line (q.prioAt th.t.fn th.t.pc line) { kind := .sync } Group.matSyncArgs th fun th _ => { th with stage := nxt }
      | .skip => .done th
      | .fail f line => .fault f line th

end

end AIRLean.Sem.GroupEval
