import Lean.Data.Json
import AIRLean.JsonUtil
import AIRLean.IR.Parse
import AIRLean.IR.Kernel
import AIRLean.Sem.MemDefs
import AIRLean.Sem.IntDefs
import AIRLean.Sem.Float
import AIRLean.Sem.MonitorCore
import AIRLean.Sem.FastDiv
import AIRLean.Sem.Concrete
import AIRLean.Sem.GroupEval
import AIRLean.Sem.ApproxRules
import AIRLean.Sem.CollSh
import AIRLean.Sem.MathTab
import AIRLean.Check.Texture
import AIRLean.Sem.MonitorAddr
import AIRLean.Rec.Case

/-! Taint monitor driver (`monitorcheck`): concrete `Ops Mem`, multi-threadgroup runner, and JSON reporter. -/

open Lean (Json)
open AIRLean.IR AIRLean.Sem AIRLean.Sem.Eval AIRLean.Sem.Shadow AIRLean.Sem.Rules
open AIRLean.Sem.Monitor AIRLean.Sem.ApproxRules AIRLean.Sem.MonitorAddr AIRLean.JsonUtil

namespace MonitorCheck

/-! ## Primitives -/

abbrev unsup {α : Type} (w : String) : R α := Concrete.unsup w
abbrev iflags := Concrete.intFlags
abbrev fkindOf := Concrete.kindOf?

def idxOf : Val → R (Nat × UInt64)
  | .int w b => pure (w, b)
  | .wide w lo _ => if okWide w then pure (64, lo) else unsup s!"gep index i{w}"
  | _ => unsup "gep index"

def callApprox (name : String) (k : FKind) : Bool :=
  match name.splitOn "." with
  | "air" :: "convert" :: _ => false
  | "air" :: fam :: _ => !Float.exactAir fam k
  | "llvm" :: base :: _ => !Float.exactLlvm base
  | _ => true

/-! ## Views of one MTLBuffer -/

abbrev Peers := Std.HashMap Nat (Array (Nat × Int))

def overlap (size o n : Nat) (d : Int) (size' : Nat) : Option (Nat × Nat × Nat) :=
  let a : Int := max (o : Int) (max 0 (-d))
  let b : Int := min ((o + n : Nat) : Int) (min (size : Int) ((size' : Int) - d))
  if a < b then some (a.toNat, (a + d).toNat, (b - a).toNat) else none

private def Peers.syncWith {S A : Type} (ps : Peers) (st : S) (id o n : Nat)
    (get : S → Nat → Option A) (sz : A → Nat) (copy : S → Nat → A → Nat → A → Nat → Nat → S) : S := Id.run do
  let some qs := ps.get? id | return st
  let some a := get st id | return st
  let mut st := st
  for (q, d) in qs do
    let some b := get st q | continue
    let some (x, y, k) := overlap (sz a) o n d (sz b) | continue
    st := copy st q a x b y k
  return st

def Peers.syncBytes (ps : Peers) (m : Mem) (id o n : Nat) : Mem :=
  ps.syncWith m id o n (·.get? ·) (·.size) fun m q a x b y k =>
    { allocs := m.allocs.set! (q - firstId) (b.put y (a.data.extract x (x + k)) (a.state.extract x (x + k)) k) }

def writesMem (name : String) : Bool :=
  ["memcpy", "memmove", "memset", "frexp", "simdgroup_matrix_8x8_store"].any (hasSub name) || isSincos name

def Peers.syncCall (ps : Peers) (m0 m : Mem) : Mem :=
  ps.fold (fun m id _ => match m0.get? id, m.get? id with
    | some a, some b => if a.data == b.data && a.state == b.state then m else ps.syncBytes m id 0 b.size
    | _, _ => m) m

def sameBad (x y : Bad) : Bool :=
  x.kind == y.kind && x.line == y.line && x.taint == y.taint && x.part == y.part && x.loc == y.loc

def sameSh (a b : MemSh) : Bool :=
  a.size == b.size && a.st == b.st && a.bads.size == b.bads.size &&
  a.bads.fold (fun ok k x => ok && (b.bads.get? k).any (sameBad x)) true

def Peers.syncShs (ps : Peers) (ms : MemShs) (id o n : Nat) : MemShs :=
  ps.syncWith ms id o n (·.get? ·) (·.1.size) fun ms q (a, _) x (b, sp) y k =>
    ms.insert q (copyBytes a x b y k, sp)

def Peers.syncChanged (ps : Peers) (ms0 ms : MemShs) : MemShs := Id.run do
  let changed := ps.fold (fun acc id _ => match ms0.get? id, ms.get? id with
    | some (a, _), some (b, _) => if sameSh a b then acc else acc.push id | _, _ => acc) #[]
  let mut ms := ms
  for id in changed do
    let qs := (ps.get? id).getD #[]
    if qs.any fun (q, _) => changed.contains q then
      for k in (qs.map (·.1)).push id do ms := ms.modify k fun (c, sp) => (c.taintAll, sp)
    else ms := ps.syncShs ms id 0 (((ms.get? id).map (·.1.size)).getD 0)
  return ms

def shWrites (L : Layout) (ps : Peers) (regs : Array Val) (sh : TSh) : POp → Option (Option (Nat × Nat × Nat))
  | .store ty _ a _ =>
    let s := (shOf sh.regs a).summary
    match ptrOf? (fetch regs a), L.info ty with
    | some q, .ok i =>
      if !(s.isExact && s.bad.isNone) then some none
      else if ps.contains q.alloc && q.off ≥ 0 then some (some (q.alloc, q.off.toNat, i.size))
      else none
    | _, _ => some none
  | .condbr c .. | .switch c .. =>
    let s := (shOf sh.regs c).summary
    if sh.path.high || (s.isExact && s.bad.isNone) then none else some none
  | .ext .. | .atomicrmw .. | .cmpxchg .. | .sync .. => some none
  | _ => none

/-! ## Pointers the host stored -/

abbrev Slots := Std.HashMap Nat (Array (Nat × Option ByteArray))

def slotTouched (sl : Slots) (q : Ptr) (n : Nat) : Bool :=
  (sl.get? q.alloc).any fun ps => ps.any fun (s, _) => q.off < ((s + 8 : Nat) : Int) && (s : Int) < q.off + n

def slotData (L : Layout) (sl : Slots) (q : Ptr) (ty : Ty) : Bool :=
  match L.info ty with
  | .ok i => slotTouched sl q i.size &&
      !(ty matches .ptr .. && i.size == 8 && (sl.get? q.alloc).any (·.any (·.1 == q.off.toNat)) && q.off ≥ 0)
  | .error _ => slotTouched sl q 1

def slotValue (L : Layout) (sl : Slots) (q : Ptr) (ty : Ty) : Option Val := do
  if ty matches .ptr .. then none
  let n ← (L.info ty).toOption.map (·.size)
  let (s, bs?) ← (sl.get? q.alloc).bind (·.find? fun (s, _) => (s : Int) ≤ q.off && q.off + n ≤ ((s + 8 : Nat) : Int))
  let bs ← bs?; let o := q.off.toNat - s
  (L.decode ty (bs.extract o (o + n)) (ByteArray.mk (Array.replicate n stInit)) 0).toOption

def slotHolder (sl : Slots) : Val → Bool | .ptr _ q => sl.contains q.alloc | _ => false

def putPtr (m : Mem) (id pos tgt : Nat) (off : Int) : Option Mem := do
  let a ← m.get? id; let x ← (⟨tgt, off⟩ : Ptr).toAddr?
  if pos + 8 > a.size then none else
  some { allocs := m.allocs.set! (id - firstId) (a.put pos (GroupEval.leBytes 8 x) (ByteArray.mk (Array.replicate 8 stInit)) 8) }

/-! ## Textures and concrete `Ops Mem` -/

abbrev Tex := AIRLean.Check.Texture.Tex

def texAnswer (texs : Array Tex) (zeroOf : Ty → Option Val) (name : String) (ty : Ty)
    (args : Array Val) (m : Mem) : Except String (Option Val × Bool × Option (Group.Loc × Nat)) :=
  match AIRLean.Check.Texture.call texs zeroOf name ty args with
  | .fail w => .error w
  | .now v unk => pure (v, unk, none)
  | .load l n u k => match Concrete.bytes.load m l n with
    | .ok bs => match k bs with | some v => pure (some v, false, some (l, n)) | none => pure (some u, true, none)
    | .error _ => pure (some u, true, none)
  | .store .. => .error "aliased buffer texture write"

def texCall (texs : Array Tex) (args : Array Val) : Bool :=
  !texs.isEmpty && args.any fun a => (AIRLean.Check.Texture.handle? texs a).isSome

def ops (L : Layout) (ftz : Bool) (rcp? : Option ByteArray := none) (peers : Peers := {})
    (texs : Array Tex := #[]) (zeroOf : Ty → Option Val := fun _ => none) : Ops Mem where
  ibin op fl _ x y :=
    if Int.Wide.isWide x || Int.Wide.isWide y then Int.Wide.binop op (iflags fl) x y else Int.V.binop op (iflags fl) x y
  icmp p _ x y :=
    if Int.Wide.isWide x || Int.Wide.isWide y then Int.Wide.icmpV p x y else Int.V.icmpV p x y
  fbin op fl k x y := match Concrete.fbinOf op, x, y, rcp? with
    | some .div, .flt _ a, .flt _ b, some t =>
      pure (.flt k (if fl.contains FastDiv.fastFlag then FastDiv.fdiv t a b else (Float.binop .div k ftz a b).bits))
    | some o, .flt _ a, .flt _ b, _ => pure (.flt k (Float.binop o k ftz a b).bits)
    | _, _, _, _ => unsup "fbin"
  fneg _ k x := match x with | .flt _ a => pure (.flt k (Float.fneg k a)) | _ => unsup "fneg"
  fcmp p _ k x y := Concrete.fcmp ftz p k x y
  icast op _ d x := match d with
    | .int w => if okWide w || Int.Wide.isWide x then Int.Wide.cast op w x else Int.V.cast op w x
    | _ => unsup "icast"
  fcast op _ s d x := match op, s, d, x with
    | .fpext, .float k, .float ko, .flt _ a => pure (.flt ko (Float.fpext k ko ftz a))
    | .fptrunc, .float k, .float ko, .flt _ a => pure (.flt ko (Float.fptrunc k ko ftz a))
    | .sitofp, .int w, .float ko, .int _ a | .uitofp, .int w, .float ko, .int _ a =>
      pure (.flt ko (Float.itof (op == .sitofp) w ko a).bits)
    | .sitofp, .int w, .float ko, .wide _ lo hi | .uitofp, .int w, .float ko, .wide _ lo hi =>
      if okWide w then pure (.flt ko (Float.itofWide (op == .sitofp) w ko lo hi).bits) else unsup "fcast"
    | .fptosi, .float k, .int w, .flt _ a | .fptoui, .float k, .int w, .flt _ a =>
      let sg := op == .fptosi
      if okWide w then pure ((Float.fptoiWide sg w k a).getD (.poison (.int w)))
      else pure ((Float.fptoi sg w k a).elim (.poison (.int w)) (.int w))
    | _, _, _, _ => unsup "fcast"
  pcast op _ d x := match op, d, x with
    | .ptrtoint, .int w, .ptr _ p => match p.toAddr? with
      | some a => pure (if okWide w then wideOfNat w a.toNat else .int w (a &&& mask w))
      | none => unsup "ptrtoint"
    | .inttoptr, .ptr _ as, .int _ a | .inttoptr, .ptr _ as, .wide _ a _ => pure (.ptr as (Ptr.ofAddr a))
    | .addrspacecast, .ptr _ as, .ptr as0 p => pure (.ptr (if p.alloc == 0 then as else as0) p)
    | _, _, _ => unsup "pcast"
  bitcast s d x := match s, d, x with
    | .int w, .float k, .int _ b => if w == k.bits then pure (.flt k b) else unsup "bitcast"
    | .float k, .int w, .flt _ b => if w == k.bits then pure (.int w b) else unsup "bitcast"
    | .int w, .int w', v => if w == w' then pure v else unsup "bitcast"
    | .float k, .float k', v => if k == k' then pure v else unsup "bitcast"
    | _, _, _ => Concrete.bitcast L s d x
  pcmp p x y := match x, y with
    | .ptr _ a, .ptr _ b => match a.toAddr?, b.toAddr? with
      | some u, some v => pure (.int 1 (if Int.icmp p 64 u v then 1 else 0))
      | _, _ => unsup "pointer compare"
    | _, _ => unsup "pointer compare"
  gep src _ b idx := match b with
    | .ptr as p => do
      let off ← L.gepOffset src (← idx.toList.mapM idxOf)
      let q := (p.off + off) % (2 ^ 64 : Int)
      pure (.ptr as ⟨p.alloc, if q ≥ 2 ^ 63 then q - 2 ^ 64 else q⟩)
    | _ => unsup "gep base"
  alloca m ty n _ := do
    let (m', p) := m.alloc .alloca 0 ((← L.info ty).alloc * n)
    pure (m', .ptr 0 p)
  free m v := match v with | .ptr _ p => m.kill p.alloc | _ => m
  load m ty v _ := match v with | .ptr _ p => do pure (← Mem.load L m ty p).1 | _ => unsup "load address"
  store m ty v x _ := match x with
    | .ptr _ p => do
      let m' ← Mem.store L m ty v p
      if peers.isEmpty then pure m' else pure (peers.syncBytes m' p.alloc p.off.toNat (← L.info ty).size)
    | _ => unsup "store address"
  call ctx name rty args m :=
    if name.startsWith "llvm.experimental.noalias" then pure (none, m)
    else if texCall texs args then match texAnswer texs zeroOf name rty args m with
      | .ok (v, _, _) => pure (v, m) | .error w => unsup w
    else if name == "air.get_read_sampler" && args.isEmpty then pure (some (.ptr 2 Ptr.null), m)
    else if peers.isEmpty || !writesMem name then Concrete.call L ftz ctx name rty args m
    else do let (v, m') ← Concrete.call L ftz ctx name rty args m; pure (v, peers.syncCall m m')
  approx i := match i.op with
    | .bin .fdiv _ _ => (fkindOf i.ty).any (Float.rcpDivision .div i.flags ·)
    | .call n _ _ _ =>
      !PackedFloat.isPackedNumeric n &&
        (Concrete.isApproxGeomOrPack n || (fkindOf i.ty).any (callApprox n ·))
    | _ => false

/-! ## Cases and JSON -/

abbrev M := ExceptT String IO

def base64? (t : String) : Option ByteArray := Id.run do
  let mut out := ByteArray.empty; let mut acc := 0; let mut bits := 0
  for b in t.toUTF8.data do
    if b == 61 then break
    let v := AIRLean.Rec.Codec.b64digit b
    if v ≥ 64 then return none
    acc := (acc <<< 6 ||| v.toNat) % 2 ^ 14; bits := bits + 6
    if bits ≥ 8 then bits := bits - 8; out := out.push (acc >>> bits).toUInt8
  return some out

private def fcValueAux (fuel : Nat) (L : Layout) (t : Ty) (v : Json) : M Val := do
  match fuel with
  | 0 => throw "unsupported: function constant nesting depth exceeded"
  | fuel + 1 =>
    let mkInt (w : Nat) (n : Int) : M Val :=
      if 1 ≤ w ∧ w ≤ 64 then pure (.int w (Float.intBits w n))
      else if 64 < w ∧ w ≤ 128 then pure (wideOfInt w n)
      else throw s!"unsupported: function constant integer width i{w}"
    match L.resolve t, v with
    | .int w, .bool b => mkInt w (if b then 1 else 0)
    | .int w, .num n =>
      if n.exponent = 0 then mkInt w n.mantissa
      else throw "unsupported: non-integral function constant for an integer"
    | .float k, .num n => pure (.flt k (Float.cvtR .double k (Float.rndFor k) n.toFloat.toBits))
    | .float k, .bool b => pure (.flt k (Float.cvtR .double k (Float.rndFor k) (if b then (1.0 : _root_.Float) else 0).toBits))
    | .vec n e, .arr xs => pure (.vec (← ((xs.toList ++ List.replicate n (Json.num 0)).take n).toArray.mapM (fcValueAux fuel L e)))
    | .vec n e, x => pure (.vec (Array.replicate n (← fcValueAux fuel L e x)))
    | _, _ => throw "unsupported: function constant type"

def fcValue (L : Layout) (t : Ty) (v : Json) : M Val := fcValueAux 1024 L t v

def jget (j : Json) (k : String) : M Json := liftExcept (j.getObjVal? k)
def jnat (j : Json) : M Nat := liftExcept j.getNat?
def jarr (j : Json) : M (Array Json) := liftExcept j.getArr?
def jstr (j : Json) : M String := liftExcept j.getStr?

def dim3 (j : Json) : M Dim3 := do let a ← jarr j; pure ⟨← jnat a[0]!, ← jnat a[1]!, ← jnat a[2]!⟩

def ranges (j : Json) : M (Array (Nat × Nat)) :=
  jarr j >>= (·.mapM fun r => do let a ← jarr r; pure (← jnat a[0]!, ← jnat a[1]!))

def tagSh (s : Sh) : String :=
  match s.bad with
  | some b => match b.kind with
    | .overflow => "int-overflow" | .undef => "undef" | .gepOob => "gep-oob"
    | .uninit => "uninit" | .inactive => "inactive" | .stale => "stale" | .race => "race"
  | none => match s.lvl with | .exact => "" | .apx => "a" | _ => "t"

private def tagAux : Nat → Shd → String
  | 0, _ => "t"
  | _, .one x => tagSh x
  | fuel + 1, .many xs =>
    let ts := xs.map fun x => match tagAux fuel x with | "" => "0" | t => t
    if ts.all (· == "0") then "" else ",".intercalate ts.toList

def tag (s : Shd) : String := tagAux 10000 s

structure Run where
  findings : Std.HashMap (String × Nat) Tier := {}
  order : Array (String × Nat) := #[]
  trace : Array (Nat × String) := #[]
  cut : Option String := none
  unknown : Option String := none

def Run.add (r : Run) (f : Finding) : Run :=
  match r.findings.get? (f.kind, f.line) with
  | some .definite => r
  | some .suspect => if f.tier == .definite then { r with findings := r.findings.insert (f.kind, f.line) f.tier } else r
  | none => { r with findings := r.findings.insert (f.kind, f.line) f.tier, order := r.order.push (f.kind, f.line) }

structure Wait where
  site : Nat × Nat
  prio : Nat
  coll : Option Group.Coll
  ty : Ty
  args : Array Val
  shs : Array Shd
  dst : Nat
  line : Nat
  entry : Option Nat
  deriving Inhabited

inductive TState where | ready | barrier | done | coll (w : Wait) deriving Inhabited

structure TH where
  t : Thread
  sh : TSh
  st : TState
  pend : List Nat := []
  deriving Inhabited

def afterOob (L : Layout) (ins : PI) (t : Thread) : Option (Thread × Option Shd) :=
  let stepWith (v : Val) :=
    some ({ t with pc := t.pc + 1, regs := t.regs.setIfInBounds ins.dst v, steps := t.steps + 1 }, some (.one { lvl := .gen }))
  match ins.op with
  | .ibin op _ _ a _ => match fetch t.regs a with
    | .int w x => stepWith (.int w (if op == .sdiv && x == (1 : UInt64) <<< (w - 1).toUInt64 then x else 0))
    | .wide w lo hi => stepWith (if op == .sdiv && wideToInt w lo hi == -(2 ^ (w - 1) : Int) then .wide w lo hi else .wide w 0 0)
    | _ => none
  | .load ty _ _ => do
    let i ← (L.info ty).toOption
    stepWith (← (L.decode ty (zeros i.size) (zeros i.size) 0).toOption)
  | .store .. => some ({ t with pc := t.pc + 1, steps := t.steps + 1 }, none)
  | _ => none

private def airAtomicTy? (name : String) : Option Ty := do
  let s ← (name.splitOn ".").getLast?
  match GroupEval.fkindOf s, GroupEval.vecAtomicTy? s with
  | some k, _ => some (.float k)
  | _, some (vn, ety) => some (.vec vn ety)
  | none, none => if s.startsWith "i" then (s.drop 1).toString.toNat?.map .int else none

private def airAtomicBytes? (name : String) : Option Nat := do
  match ← airAtomicTy? name with
  | .float k => some (k.bits / 8)
  | .int w => some (w / 8)
  | .vec vn (.float k) => some (vn * (k.bits / 8))
  | .vec vn (.int w) => some (vn * (w / 8))
  | _ => none

def atomicAccess (L : Layout) (regs : Array Val) : POp → Option (Opnd × Nat × Bool × Option Opnd)
  | .atomicrmw _ _ ty a _ => (L.info ty).toOption.map fun i => (a, i.size, true, none)
  | .cmpxchg _ _ _ _ a c _ => match fetch regs c with
    | .int w _ => some (a, w / 8, true, none) | .flt k _ => some (a, k.bits / 8, true, none) | _ => none
  | .sync (.atomic name) _ as _ => do
    let a ← if GroupEval.isCoherentStore name then as[1]? else as[0]?
    let bytes ← airAtomicBytes? name
    some (a, bytes, !hasSub name ".load", if hasSub name ".cmpxchg" then as[1]? else none)
  | _ => none

def atomicTy (op : AtomicOp) (ty : Ty) (vals : Array Val) : Option Ty :=
  match op with
  | .rmw .. => some ty
  | .cmpxchg .. => match (vals[0]? : Option Val) with | some (.int w _) => some (.int w) | some (.flt k _) => some (.float k) | _ => none
  | .air name => airAtomicTy? name

def fits (op : AtomicOp) (ty : Ty) (x : Val) : Bool :=
  match ty, x, op with
  | .int w, .int w' _, _ => w == w'
  | .float k, .flt k' _, _ => k == k'
  | .vec n _, .vec es, _ => es.size == n
  | _, .agg _, .cmpxchg .. => true
  | _, _, _ => false

def atomicDo (op : AtomicOp) (vals : Array Val) (old : Val) (exp : Option Val) :
    Option (Option Val × Option Val) :=
  let rmwDo (o? : Option RmwOp) (v? : Option Val) : Option (Option Val × Option Val) := do
    let o ← o?
    match old, v? with
    | .int w x, some (.int _ v) => some (some (.int w (← (GroupEval.rmw o w x v).toOption)), some old)
    | .flt k x, some (.flt _ v) => some (some (.flt k (← (GroupEval.rmwF o k x v).toOption)), some old)
    | _, _ => none
  let casDo (cmp? nv? : Option Val) (wrapAgg : Bool) : Option (Option Val × Option Val) := do
    let (eq, nv) ← match old, cmp?, nv? with
      | .int w x, some (.int _ c), some (.int _ nv) => some (x == c, Val.int w nv)
      | .flt k x, some (.flt _ c), some (.flt _ nv) => some (x == c, Val.flt k nv)
      | _, _, _ => none
    some (if eq then some nv else none, some (if wrapAgg then .agg #[old, .int 1 (if eq then 1 else 0)] else old))
  match op with
  | .rmw o _ => rmwDo (some o) vals[0]?
  | .cmpxchg .. => casDo vals[0]? vals[1]? true
  | .air name =>
    let parts := name.splitOn "."
    let signed := (parts.drop 4).dropLast.contains "s"
    match parts[3]?.getD "" with
    | "load" => some (none, some old)
    | "store" => vals[0]?.map fun v => (some v, none)
    | "cmpxchg" => casDo exp vals[1]? false
    | aop => rmwDo (match old with | .int .. => GroupEval.airRmw aop signed | .flt .. => GroupEval.airRmwF aop | _ => none) vals[0]?

def stopped (r : Run) (line : Nat) : Run :=
  if r.unknown.isSome then r else { r with unknown := some s!"a thread stopped at its fault at line {line}" }

def cutAt (r : Run) (tr : Bool) (k : Nat) (why : Option String) : Run :=
  { r with cut := why, trace := if tr then r.trace.modify k fun (l, _) => (l, "!") else r.trace }

def zeroOf : Val → Val
  | .undef (.float k) => .flt k 0
  | .undef (.vec n (.float k)) => .vec (Array.replicate n (.flt k 0))
  | v => v

def fireCollectives (ths : Array TH) (measured : Bool) :
    Except String (Array TH × Array (Nat × Shd) × Option String) := do
  let mut ths := ths; let mut unk : Option String := none; let mut tags : Array (Nat × Shd) := #[]
  let tidx (th : TH) := th.t.ctx.tidx
  let sgs := (ths.filterMap fun th => match th.st with | .coll _ => some (tidx th / Group.SIMD) | _ => none).toList.eraseDups
  for sg in sgs do
    let ws := (ths.zipIdx.filterMap fun (th, i) =>
      if tidx th / Group.SIMD == sg then match th.st with | .coll w => some (i, th, w) | _ => none else none).toList
    let some (_, _, best) := ws.foldl (fun b x => match b with
      | some (_, _, bw) => if x.2.2.prio < bw.prio then some x else b | none => some x) none | continue
    let lanes := (ws.filter (·.2.2.site == best.site)).toArray.qsort fun (_, a, _) (_, b, _) => tidx a < tidx b
    let release (ths : Array TH) (i : Nat) (th : TH) (w : Wait) (v : Option Val) (s : Shd) : Array TH :=
      let sh := if w.dst == 0 then th.sh else { th.sh with regs := th.sh.regs.setIfInBounds w.dst (writeSh th.sh.path s) }
      ths.set! i { th with t := resume th.t v, sh, st := .ready }
    match best.coll with
    | none => for (i, th, w) in lanes do ths := release ths i th w none .exact
    | some c =>
      let cs := lanes.toList.map fun (_, th, w) => (tidx th, (c, w.args))
      let outs ← match Group.combine cs with
        | .ok o => pure o | .error (.unsupported w) => throw s!"unsupported: {w}" | .error _ => throw "unsupported: collective operands"
      let unknown := outs.any (·.approx)
      let outs := outs.map fun o => if o.approx then { o with val := zeroOf o.val } else o
      if unknown && unk.isNone then unk := some "float SIMD reduction"
      let mmaUnk := !measured && c.kind matches .mma _
      if mmaUnk && unk.isNone then unk := some "simdgroup_matrix"
      let ids ← if !CollSh.moves c.kind then pure #[] else match CollSh.srcIds cs with
        | .ok o => pure o | .error _ => throw "unsupported: collective operands"
      let act := lanes.foldl (fun a (_, th, w) =>
        a.set! (tidx th % Group.SIMD) (some (w.shs, th.sh.path.high))) (Array.replicate Group.SIMD none)
      let shs := CollSh.collShs c best.line (match best.ty with | .vec n _ => some n | _ => none) act ids
      let shs := if unknown || mmaUnk then shs.map (·.map unknownSh) else shs
      for (i, th, w) in lanes do
        let o := outs.getD (tidx th % Group.SIMD) default
        let s := shs.getD (tidx th % Group.SIMD) .exact
        ths := release ths i th w (if w.ty == .void then none else some o.val) s
        if let some k := w.entry then tags := tags.push (k, writeSh th.sh.path s)
  return (ths, tags, unk)

def matRun (env : Env Mem) (mf : MFn) (peers : Peers) (t : Thread) (m : Mem) (sh0 : TSh)
    (ms0 : MemShs) (ins : PI) (a : Bool × Opnd × Ty × Nat × Ptr × Ptr) (args : Array Opnd) :
    Option (Thread × Mem × TSh × MemShs × Array Finding) := do
  let (store, pop, e, esz, p0, p1) := a
  let L := env.layout; let regs := t.regs; let pa := sh0.path; let line := ins.line
  let lt ← ltree L 64 e 0
  let ops := args.extract (if store then 1 else 0) args.size
  let asSh := matAddrSh sh0.regs ops ((fetch regs (ops.getD 1 (.const unset))) matches .int ..)
  let oob : Array Finding :=
    (match asSh.bad with | some b => if b.kind == Kind.gepOob then #[] else (Finding.use? line pa asSh .address).toArray | none => #[]).push
      (Finding.access (if store then "oob-write" else "oob-read") line pa asSh)
  let next (t : Thread) : Thread := { t with pc := t.pc + 1, steps := t.steps + 1 }
  if !store then
    let (out, taint) := addrUse false line pa asSh #[]
    let elem (q : Ptr) : Option (Val × Shd × Array Finding) :=
      match m.access q esz false with
      | .ok _ => do
        let v ← (Mem.load L m e q).toOption.map (·.1)
        let s := match ms0.get? q.alloc with | some (cell, _) => loadSh cell q.alloc q.off.toNat line lt | none => .one { lvl := .both }
        pure (v, if taint then s.raise else s, out)
      | .error (.oob ..) | .error (.nullDeref _) | .error (.dead ..) => do
        pure (← (L.decode e (zeros esz) (zeros esz) 0).toOption, .one { lvl := .gen }, oob)
      | .error _ => none
    let (v0, s0, f0) ← elem p0; let (v1, s1, f1) ← elem p1
    let n ← match ins.op with | .ext _ ty _ => (match L.resolve ty with | .vec n _ => some n | _ => none) | _ => none
    let v : Val := .vec (#[v0, v1] ++ Array.replicate (n - 2) (.undef e))
    let s : Shd := .many (#[s0, s1] ++ Array.replicate (n - 2) (.one { bad := some { kind := .undef, line } }))
    pure (next { t with regs := t.regs.setIfInBounds ins.dst v }, m,
      { sh0 with regs := sh0.regs.setIfInBounds ins.dst (writeSh pa s) }, ms0, f0 ++ f1)
  else
    let (ms, mw) := addrTaint env mf regs sh0.regs pa pop asSh ms0
    let (out, taint) := addrUse true line pa asSh #[]
    let .vec vs := fetch regs (args.getD 0 (.const unset)) | none
    let sv := shOf sh0.regs (args.getD 0 (.const unset))
    let one (st : Mem × MemShs × Array Finding) (k : Nat) (q : Ptr) : Option (Mem × MemShs × Array Finding) :=
      let (m, ms, fs) := st
      match m.access q esz true with
      | .ok _ => do
        let m ← (Mem.store L m e (vs.getD k default) q).toOption
        let m := if peers.isEmpty then m else peers.syncBytes m q.alloc q.off.toNat esz
        let s := let s := sv.get k; if taint || pa.high then s.raise else s
        match ms.get? q.alloc with
        | some (_, sp) =>
          let rep := if (sp == 1 || sp == 2) && s.summary.bad.isSome then reportable (env.extent? q.alloc) sp q.off esz s lt else none
          let (fs, s) := match rep with
            | some (x, unknown) =>
              (fs ++ ((Finding.use? line pa x .store).map fun f => if unknown then f.weaken else f).toArray, Shd.one { lvl := .both })
            | none => (fs, s)
          pure (m, ms.modify q.alloc fun (cell, sp) => (storeSh s q.off.toNat cell lt, sp), fs)
        | none => pure (m, taintEverything ms, fs)
      | .error (.oob ..) | .error (.nullDeref _) | .error (.dead ..) | .error (.constWrite ..) => pure (m, ms, fs ++ oob)
      | .error _ => none
    let (m, ms, fs) ← one (← one (m, ms, #[]) 0 p0) 1 p1
    pure (next t, m, sh0.raiseMw mw, ms, out ++ fs)

def runGroup (env : Env Mem) (o : Ops Mem) (p : Prog) (mp : MProg) (budget : Nat)
    (traced : Option Nat) (ths : Array TH) (m : Mem) (ms : MemShs) (r : Run)
    (annotated : Nat → Bool := fun _ => false) (unbound : Nat → Nat → Bool := fun _ _ => false)
    (anyUnbound : Bool := false) (ftz : Bool := true) (peers : Peers := {}) (slots : Slots := {})
    (texs : Array Tex := #[]) (zeroOf : Ty → Option Val := fun _ => none)
    (measured : Bool := false) (ga : Array AIRLean.Check.GA := #[]) :
    Except String (Mem × MemShs × Run) := do
  let mut ths := ths; let mut m := m; let mut ms := ms; let mut r := r
  let mut races : Races := {}; let mut held : Array (Finding × Nat × Nat × Nat) := #[]
  repeat
    for i in [0:ths.size] do
      let mut th := ths[i]!
      if !(th.st matches .ready) then continue
      let tr := traced == some i
      repeat
        if th.t.steps ≥ budget then return (m, ms, cutAt r false 0 <| some "step budget")
        let ins := (p.fns.getD th.t.fn default).code.getD th.t.pc default
        let n0 := r.trace.size
        if tr then r := { r with trace := r.trace.push (ins.line, "") }
        let (t0, subs) := gaSubst ga ins.op th.t
        th := { th with t := t0 }
        let mat := matAccess env.layout th.t.regs (th.t.ctx.tidx % Group.SIMD) ins.op
        let acc := tgAccess? env.layout ms th.t.regs ins.op ++ match mat with
          | some (w, _, _, n, p0, p1) =>
            if (ms.get? p0.alloc).any (·.2 == 3) && p0.off ≥ 0 && p1.off ≥ 0 then
              #[(p0.alloc, p0.off.toNat, n, w), (p1.alloc, p1.off.toNat, n, w)] else #[]
          | none => #[]
        let checkUnbound (a : Opnd) : Bool :=
          match ((mp.fns[th.t.fn]?).getD none).bind (opndRoots · a) with
          | some rs => rs.any (fun | .param i => unbound th.t.fn i | _ => false) | none => true
        let viaUnbound := anyUnbound && match ins.op with
          | .load _ a _ | .store _ _ a _ | .atomicrmw _ _ _ a _ | .cmpxchg _ _ _ _ a _ _ =>
            (ptrOf? (fetch th.t.regs a)).any (·.alloc == 0) && checkUnbound a
          | .sync (.atomic _) _ _ _ => match atomicAccess env.layout th.t.regs ins.op with
            | some (a, _, _, _) => (ptrOf? (fetch th.t.regs a)).any (·.alloc == 0) && checkUnbound a | none => false
          | _ => match mat with | some (_, pop, _, _, p0, _) => p0.alloc == 0 && checkUnbound pop | none => false
        let w? := if peers.isEmpty then none else shWrites env.layout peers th.t.regs th.sh ins.op
        let ms0 : MemShs := if w? matches some none then ms else {}
        let slotRead := !slots.isEmpty && match ins.op with
          | .load ty a _ => (ptrOf? (fetch th.t.regs a)).any (slotData env.layout slots · ty) | _ => false
        let slotVal := if !slotRead then none else match ins.op with
          | .load ty a _ => (ptrOf? (fetch th.t.regs a)).bind (slotValue env.layout slots · ty) | _ => none
        if !slots.isEmpty then
          let why : Option String := match ins.op with
            | .store ty _ a _ =>
              if (ptrOf? (fetch th.t.regs a)).any fun q => slotTouched slots q (((env.layout.info ty).toOption.map (·.size)).getD 1)
              then some "a store to a pointer the host stored" else none
            | .atomicrmw .. | .cmpxchg .. | .sync (.atomic _) .. =>
              if (addrOpnds ins.op).any (slotHolder slots <| fetch th.t.regs ·)
              then some "an atomic on memory holding pointers the host stored" else none
            | .ext _ _ args =>
              if args.any (slotHolder slots <| fetch th.t.regs ·)
              then some "a call on memory holding pointers the host stored" else none
            | _ => none
          if let some w := why then return (m, ms, cutAt r tr n0 <| some s!"unsupported: {w}")
        let texUnk := match ins.op with
          | .ext name ty args =>
            let vs := args.map (fetch th.t.regs)
            if !texCall texs vs then false else
            match texAnswer texs zeroOf name ty vs m with
            | .ok (_, unk, some (l, n)) => unk || !((ms.get? l.alloc).any fun (c, _) => let x := c.load l.off n ins.line; x.isExact && x.bad.isNone)
            | .ok (_, unk, none) => unk | .error _ => false
          | _ => false
        let run? := match mat, ins.op, (mp.fns[th.t.fn]?).getD none with
          | some a, .ext _ _ args, some mf => matRun env mf peers th.t m th.sh ms ins a args | _, _, _ => none
        let ⟨out, sh, ms', fs⟩ := match run? with
          | some (t', m', sh', ms', fs) => (⟨.next t' m' (), sh', ms', fs⟩ : MRes Mem)
          | none => mstep env o p mp th.t m th.sh ms #[]
        let out := match out, slotVal with
          | .next t m' u, some v => Eval.Out.next { t with regs := t.regs.setIfInBounds ins.dst v } m' u | out, _ => out
        let out := if subs.isEmpty then out else match out with
          | .next t m' u => .next (restore subs t) m' u | .stop e t m' u => .stop e (restore subs t) m' u
        let slotUnk := slotRead && slotVal.isNone
        let sh := if slotUnk || texUnk then { sh with regs := sh.regs.modify ins.dst Shd.raise } else sh
        if slotUnk && r.unknown.isNone then r := { r with unknown := some "a stored pointer read as data" }
        if texUnk && r.unknown.isNone then r := { r with unknown := some "a texture value" }
        let tg (id : Nat) : Bool := (ms.get? id).any (·.2 == 3)
        ms := match w? with
          | some (some (id, off, n)) => peers.syncShs ms' id off n
          | some none => peers.syncChanged ms0 ms'
          | none => ms'
        for f in fs do
          let f := match f.basis, f.kind with
            | .use _ s _, "oob-tensor" => if (s.bad.bind (·.loc)).any (annotated ·.1) then { f with kind := "oob-annotated" } else f
            | _, _ => f
          let f := if viaUnbound && (f.kind == "oob-read" || f.kind == "oob-write") then f.weaken else f
          match f.tgUninit? tg with | some (id, off, n) => held := held.push (f, id, off, n) | none => r := r.add f
        if out matches .next .. then for (id, off, n, w) in acc do races := races.access i id off n w
        let setTag (r : Run) (k : Nat) (s : Shd) : Run := { r with trace := r.trace.modify k fun (l, _) => (l, tag s) }
        let faultStop (r : Run) (markStopped : Bool) : Run :=
          let r := if tr then { r with trace := r.trace.modify n0 fun (l, _) => (l, "!") } else r
          if markStopped then stopped r ins.line else r
        match out with
        | .next t m' _ =>
          m := m'
          if tr then
            if t.depth > th.t.depth then th := { th with pend := n0 :: th.pend }
            else if t.depth < th.t.depth then
              if let k :: rest := th.pend then
                if th.t.dst != 0 then r := setTag r k (sh.regs.getD th.t.dst .exact)
                th := { th with pend := rest }
            else if ins.dst != 0 && t.depth == th.t.depth then r := setTag r n0 (sh.regs.getD ins.dst .exact)
          th := { th with t, sh }
        | .stop e t m' _ =>
          m := m'; th := { th with t, sh }
          match e with
          | .done _ => th := { th with st := .done }; break
          | .fault (.unsupported w) _ => return (m, ms, cutAt r tr n0 <| some s!"unsupported: {w}")
          | .fault .budget _ => return (m, ms, cutAt r tr n0 <| some "step budget")
          | .fault (.oob ..) _ | .fault .divByZero _ | .fault .divOverflow _ =>
            match afterOob env.layout ins t with
            | some (t', s?) =>
              let sh := match s? with | some d => { sh with regs := sh.regs.setIfInBounds ins.dst (writeSh sh.path d) } | none => sh
              if tr && ins.dst != 0 then r := setTag r n0 (sh.regs.getD ins.dst .exact)
              th := { th with t := t', sh }
            | none => r := faultStop r true; th := { th with st := .done }; break
          | .fault .unreachable _ => r := faultStop r false; th := { th with st := .done }; break
          | .fault _ _ => r := faultStop r true; th := { th with st := .done }; break
          | .barrier false .. => th := { th with t := resume t none, st := .barrier }; break
          | .barrier true _ prio line =>
            th := { th with t, sh, st := .coll { site := (t.fn, line), prio, coll := none, ty := .void,
                                                 args := #[], shs := #[], dst := 0, line, entry := none } }; break
          | .simd name ty vs consts prio line =>
            match GroupEval.collOf name ty consts ftz with
            | .ok c =>
              let shs := match ins.op with | .sync _ _ as _ => as.map (shOf sh.regs) | _ => #[]
              th := { th with t, sh, st := .coll { site := (t.fn, line), prio, coll := some c, ty, args := vs, shs,
                                                   dst := ins.dst, line, entry := if tr then some n0 else none } }; break
            | .error (.unsupported w) => return (m, ms, cutAt r tr n0 <| some s!"unsupported: {w}")
            | .error _ => return (m, ms, cutAt r tr n0 <| some s!"unsupported: collective {name}")
          | .fence .. => th := { th with t := resume t none }
          | .atomic aop ty ptr vals _ =>
            match ptrOf? ptr, atomicAccess env.layout t.regs ins.op with
            | some q, some (a, n, write, exp?) =>
              let mut v := if ty == .void then none else
                (env.layout.info ty).toOption.bind fun i => (env.layout.decode ty (zeros i.size) (zeros i.size) 0).toOption
              match m.access q n write with
              | .ok _ =>
                if let some vt := atomicTy aop ty vals then
                  let expAt := if exp?.isSome then vals[0]? else none
                  let exp := expAt.bind fun e => (o.load m vt e none).toOption
                  if let .ok old := o.load m vt ptr none then
                    if let some (w?, res?) := atomicDo aop vals old exp then
                      let m1 := match w? with | some x => (o.store m vt x ptr none).toOption | none => some m
                      let m1 := match m1, expAt, w?, aop with
                        | some m1, some e, none, .air _ => (o.store m1 vt old e none).toOption | m1, _, _, _ => m1
                      if let some m1 := m1 then
                        m := m1
                        if ty != .void then if let some x := res? then if fits aop ty x then v := some x
                let ms0 := ms
                if let some (c, sp) := ms.get? q.alloc then ms := ms.insert q.alloc (c.taintAll, sp)
                if exp?.isSome then
                  if let some qe := vals[0]?.bind ptrOf? then
                    if let some (c, sp) := ms.get? qe.alloc then ms := ms.insert qe.alloc (c.taintAll, sp)
                if !peers.isEmpty then ms := peers.syncChanged ms0 ms
              | .error _ =>
                let f := Finding.access (if write then "oob-write" else "oob-read") ins.line th.sh.path (shOf th.sh.regs a).summary
                r := r.add (if viaUnbound then f.weaken else f)
              let sh := if ins.dst == 0 then sh else { sh with regs := sh.regs.setIfInBounds ins.dst (.one { lvl := .both }) }
              if tr && ins.dst != 0 then r := setTag r n0 (sh.regs.getD ins.dst .exact)
              if r.unknown.isNone then r := { r with unknown := some "atomic" }
              th := { th with t := resume t v, sh }
            | _, _ => return (m, ms, cutAt r tr n0 <| some "unsupported: atomic")
          | .load .. | .store .. | .call .. => return (m, ms, cutAt r tr n0 <| some "unsupported: shared-memory event")
      ths := ths.set! i th
    if ths.any (·.st matches .coll _) then
      match fireCollectives ths measured with
      | .ok (ths', tags, unk) =>
        ths := ths'
        if unk.isSome && r.unknown.isNone then r := { r with unknown := unk }
        for (k, s) in tags do r := { r with trace := r.trace.modify k fun (l, _) => (l, tag s) }
        continue
      | .error w =>
        let es := ths.filterMap fun th => match th.st with | .coll w => w.entry | _ => none
        return (m, ms, es.foldl (fun r k => cutAt r true k (some w)) r)
    let live := ths.filter fun th => !(th.st matches .done)
    if live.isEmpty then break
    if live.all (·.st matches .barrier) then
      ths := ths.map fun th => if th.st matches .barrier then { th with st := .ready } else th
      races := races.barrier
    else break
  for (f, id, off, n) in held do if !races.hit id off n then r := r.add f
  return (m, ms, r)

def parseKernel (path : System.FilePath) (kernel : String) : M Module := do
  match AIRLean.IR.Kernel.parseKernel (← IO.FS.readBinFile path) kernel with
  | .ok m => pure m | .error e => throw s!"unsupported: parse error {e.line}: {e.msg}"

def opsM (L : Layout) (ftz : Bool) (rcp? : Option ByteArray) (math? : Option MathTab.Tab)
    (peers : Peers := {}) (texs : Array Tex := #[]) (zeroOf : Ty → Option Val := fun _ => none) : Ops Mem :=
  let base := ops L ftz rcp? peers texs zeroOf
  match math? with | some t => MathTab.ops t ftz base | none => base

private def resolveAirPath (dir : System.FilePath) (s : String) : M System.FilePath := do
  let p : System.FilePath := s
  if p.isAbsolute then pure p else pure (dir / (← AIRLean.Rec.Case.safeRelPath "air" s))

def loadCase (dir : System.FilePath) : M (Json × (String → M ByteArray) × Module) := do
  let parseDocMod (doc : Json) : M Module := do
    parseKernel (← resolveAirPath dir (← jstr (← jget doc "air"))) (← jstr (← jget doc "kernel"))
  if ← (dir / "launch.json").pathExists then
    let run ← match Json.parse (← IO.FS.readFile (dir / "launch.json")) with
      | .ok j => pure j | .error e => throw s!"launch.json: {e}"
    let mod ← parseDocMod run
    match ← (AIRLean.Rec.Case.build dir mod).toBaseIO with
    | .ok (.ok (c, files)) =>
      return (c, fun k => match files.find? (·.1 == k) with | some (_, b) => pure b | none => throw s!"no case file {k}", mod)
    | .ok (.error e) => throw s!"unsupported: {e}"
    | .error e => throw s!"cannot read the launch: {e}"
  let c ← liftExcept (Json.parse (← IO.FS.readFile (dir / "case.json")))
  let mod ← parseDocMod c
  return (c, fun k => do IO.FS.readBinFile (dir / (← AIRLean.Rec.Case.safeRelPath "file" k)), mod)

def writeCase (dir : System.FilePath) : M Unit := do
  let (c, file, _) ← loadCase dir
  IO.FS.createDirAll (dir / "case")
  IO.FS.writeFile (dir / "case" / "case.json") c.compress
  for a in (c.getObjValD "allocs").getArr?.toOption.getD #[] do
    let f ← jstr (← jget a "file")
    IO.FS.writeBinFile (dir / "case" / (← AIRLean.Rec.Case.safeRelPath "alloc" f)) (← file f)

def runCase (rcp? : Option ByteArray) (dir : System.FilePath) (math? : Option MathTab.Tab := none) : M Run := do
  let (c, file, mod) ← loadCase dir
  let kname ← jstr (← jget c "kernel")
  let L := Layout.ofModule mod
  let ftz := jBool (← jget c "options") "ftz" true
  let fcs ← jget c "function_constants"
  let ptrAs (ty : Ty) : AddrSpace := match mod.resolve ty with | .ptr _ as => as | _ => 1
  let mut mem : Mem := {}; let mut ms : MemShs := {}
  let allocs ← jarr (← jget c "allocs")
  let mut shared : Array (String × Nat × Nat) := #[]
  for a in allocs do
    let sp ← jnat (← jget a "space")
    let data ← file (← jstr (← jget a "file"))
    let (m', ptr) := mem.alloc (if sp == 2 then .constant else .buffer 0) sp data.size (some data)
    mem := m'
    let mut s := MemSh.new data.size true false
    for (lo, hi) in ← ranges (← jget a "generated") do s := s.setBits lo (hi - lo) fGen true
    for (lo, hi) in ← ranges (← jget a "stale") do s := s.setBits lo (hi - lo) fStale true
    ms := ms.insert ptr.alloc (s, sp)
    if let some st := jStr? a "store" then shared := shared.push (st, ptr.alloc, jNat a "sbase")
  let peers : Peers := shared.foldl (fun ps (st, id, b) =>
    let qs := shared.filterMap fun (st', id', b') => if st' == st && id' != id then some (id', (b : Int) - b') else none
    if qs.isEmpty then ps else ps.insert id qs) {}
  let mut slots : Slots := {}
  for sj in (c.getObjValD "slots").getArr?.toOption.getD #[] do
    let some (k, pos, j, off) := (do
        let a ← sj.getArr?.toOption
        pure (← a[0]?.bind (·.getNat?.toOption), ← a[1]?.bind (·.getNat?.toOption),
              ← a[2]?.bind (·.getNat?.toOption), ← a[3]?.bind (·.getInt?.toOption)))
      | throw "a slot of four numbers"
    let host := ((sj.getArrVal? 4).toOption.bind (·.getNat?.toOption)).bind fun x =>
      if x < 2 ^ 64 then some (GroupEval.leBytes 8 x.toUInt64) else none
    if peers.contains (firstId + k) then throw "unsupported: a stored pointer in a view of a shared MTLBuffer"
    let some m' := putPtr mem (firstId + k) pos (firstId + j) off
      | throw "unsupported: a stored pointer outside its holder or its target's address window"
    mem := m'
    slots := slots.insert (firstId + k) (((slots.get? (firstId + k)).getD #[]).push (pos, host))
  let rows (k : String) : Array (Array Int) :=
    ((c.getObjValD k).getArr?.toOption.getD #[]).filterMap fun r => r.getArr?.toOption.bind (·.mapM (·.getInt?.toOption))
  let gaRows := rows "gpu_addresses"
  let mut ga : Array AIRLean.Check.GA := #[]
  for g in gaRows do
    let (some lo, some hi, some k, some st) := (g[0]?, g[1]?, g[2]?, g[3]?) | continue
    let some aj := allocs[k.toNat]? | continue
    if st != 0 || lo < 0 || hi < lo || k < 0 then continue
    ga := ga.push { lo := lo.toNat, hi := hi.toNat, alloc := firstId + k.toNat, space := jNat aj "space" 1 }
  let inRows (rs : Array (Array Int)) (x : Int) : Bool :=
    rs.any fun r => match r[0]?, r[1]? with | some lo, some hi => lo ≤ x && x < hi | _, _ => false
  let rawExact (x : Int) : Bool := inRows (rows "non_resident") x || inRows gaRows x
  let globalSize (g : GlobalVar) : M Nat := match L.info g.ty with
    | .ok i => pure i.size | .error _ => throw s!"unsupported: global @{g.name} layout"
  let mut gtab : Std.HashMap String Val := {}; let mut tgGlobals : Array GlobalVar := #[]
  for g in mod.globals do
    if g.name.startsWith "llvm." then continue
    if g.as == 3 then tgGlobals := tgGlobals.push g; continue
    let fc := mod.functionConstants.find? (·.global == some g.name)
    if fc.isSome || g.externallyInitialized then
      let size ← globalSize g
      let v? := (fc.bind (·.index)).bind fun i => jGet? fcs (toString i)
      let (dc, known) ← match v? with
        | none => pure (ByteArray.mk (Array.replicate size 0), false)
        | some e => match jGet? e "raw" with
          | some (.str r) =>
            let some b := base64? r | throw s!"unsupported: function constant @{g.name}: raw bytes"
            pure (ByteArray.mk ((b.toList ++ List.replicate size 0).take size).toArray, true)
          | some .null | none =>
            let val ← fcValue L g.ty ((jGet? e "value").getD e)
            match L.encode g.ty val size with
            | .ok (dc, _) => pure (dc, !(L.resolve g.ty matches .float _ | .vec _ (.float _)))
            | .error _ => throw s!"unsupported: function constant @{g.name}"
          | some _ => throw s!"unsupported: function constant @{g.name}: raw bytes"
      let (m', ptr) := mem.alloc .global g.as size (some dc); mem := m'
      ms := ms.insert ptr.alloc (MemSh.new size true !known, g.as); gtab := gtab.insert g.name (.ptr g.as ptr)
    else if let some v := g.init then
      let gt := gtab
      let val ← match constVal (opsM L ftz rcp? math?) mod (gt.get? ·) 64 v with
        | .ok x => pure x | .error e => throw s!"unsupported: global @{g.name}: {repr e}"
      let size ← globalSize g
      let (dc, _) ← match L.encode g.ty val size with
        | .ok x => pure x | .error _ => throw s!"unsupported: global @{g.name} encoding"
      let (m', ptr) := mem.alloc .global g.as size (some dc); mem := m'
      ms := ms.insert ptr.alloc (MemSh.new size true false, g.as); gtab := gtab.insert g.name (.ptr g.as ptr)
  let some f := mod.functions.find? (·.name == kname) | throw s!"kernel {kname} not found"
  let some ki := mod.kernels.find? (·.name == kname) | throw s!"kernel {kname}: no metadata"
  let bindings ← jarr (← jget c "bindings")
  let mut extents : Std.HashMap Nat (Nat × Nat) := {}; let mut annotated : Std.HashSet Nat := {}
  for b in bindings do
    let some k := jNat? b "alloc" | continue
    if !jBool b "whole" then continue
    let some e := (b.getObjValAs? (Array Int) "extent").toOption | continue
    let (some lo, some hi) := (e[0]?, e[1]?) | continue
    if lo < 0 || hi < lo then continue
    let (lo, hi) := (lo.toNat, hi.toNat); let id := firstId + k
    extents := extents.insert id (match extents.get? id with | some (a, b) => (min a lo, max b hi) | none => (lo, hi))
    if jStr? b "extent_src" == some "annotation" then annotated := annotated.insert id
  let mut unbound : Std.HashMap Nat Val := {}; let mut unboundParams : Std.HashSet Nat := {}
  for a in ki.args do
    if !(a.kind matches .buffer) then continue
    let loc := a.location.getD 0
    if bindings.any (jNat? · "index" == some loc) then continue
    unbound := unbound.insert loc (.ptr (f.params[a.index]?.map (ptrAs ·.ty) |>.getD 1) ⟨0, 0⟩)
    if !a.unused then unboundParams := unboundParams.insert a.index
  let mut handles : Std.HashMap Nat Val := {}; let mut texArgs : Array (KernelArg × Nat) := #[]
  for a in ki.args do
    if !(a.kind matches .texture | .sampler | .raytracing) then continue
    let some (.ptr _ as) := f.params[a.index]?.map (mod.resolve ·.ty)
      | throw s!"unsupported: a texture, sampler or raytracing argument that is not a pointer"
    let (m', ptr) := mem.alloc (.buffer 0) as 0 (some .empty); mem := m'
    handles := handles.insert a.index (.ptr as ptr)
    if a.kind != .raytracing then texArgs := texArgs.push (a, ptr.alloc)
  let mut texs0 : Array Tex := #[]
  if !texArgs.isEmpty then
    let mut views : Array (String × Nat × AddrSpace × Int × Nat) := #[]; let mut fixed : Array String := #[]
    let fx := (c.getObjValD "pointer_fixups").getArr?.toOption.getD #[]
    for b in bindings do
      let some k := jNat? b "alloc" | continue
      let some aj := allocs[k]? | continue
      let some st := jStr? aj "store" | continue
      if jStr? b "kind" != some "buffer" then continue
      let off := jNat b "offset"
      let mtl := if jBool b "whole" then off else jNat aj "abase"
      views := views.push (st, firstId + k, jNat aj "space" 1, (off : Int) - mtl, jNat aj "size")
      if fx.any fun x => jStr? x "in" != some "bytes" && jNat? x "index" == jNat? b "index" then fixed := fixed.push st
    let stores := allocs.filterMap (jStr? · "store")
    texs0 ← match AIRLean.Check.Texture.make c texArgs views stores.contains fixed.contains with
      | .ok ts => pure ts | .error w => throw s!"unsupported: {w}"
  let tgmem ← jget c "threadgroup_memory"
  let disp ← jstr (← jget c "dispatch")
  let grid ← dim3 (← jget c "grid")
  let tsz ← dim3 (← jget c "threadgroup_size")
  let tgs ← dim3 (← jget c "threadgroups_per_grid")
  let gridT : Dim3 := if disp == "threads" then grid else ⟨grid.x * tsz.x, grid.y * tsz.y, grid.z * tsz.z⟩
  let budget ← jnat (← jget c "max_steps_per_thread")
  let traceTh : Option (Dim3 × Dim3) ← match c.getObjValD "trace_thread" with
    | .null => pure none
    | j => do let a ← jarr j; pure (some (← dim3 a[0]!, ← dim3 a[1]!))
  let mp := MProg.build mod
  let mkEnv (o : Ops Mem) (gt : Std.HashMap String Val) (withExt : Bool) : Prog × Env Mem :=
    let (p, ars) := withRules (prepare o mod (gt.get? ·)) (ftz && rcp?.isSome)
    let p := match math? with | some t => MathTab.markProg ftz p t.hasExp2 t.tableFtz | none => p
    (p, { layout := L, global? := (gt.get? ·), approxAt := approxAt ftz ars,
          extent? := if withExt then (extents.get? ·) else fun _ => none,
          nonres := if withExt then rawExact else fun _ => false,
          alloc? := fun m id => (m.get? id).bind fun a => if a.live then some (a.size, a.as) else none })
  let mut run : Run := {}
  if !mod.staticInits.isEmpty then
    let o := opsM L ftz rcp? math?
    let (p, env) := mkEnv o gtab false
    for nm in mod.staticInits do
      let some fi := p.find? nm | throw s!"unsupported: static initialiser {nm}"
      let ctx : ThreadCtx := { tg := ⟨0, 0, 0⟩, lid := ⟨0, 0, 0⟩, tsz, dispatchTsz := tsz, tgs, grid := gridT, tidx := 0 }
      let t ← match start p ctx fi #[] with | .ok t => pure t | .error e => throw s!"unsupported: static initialiser {repr e}"
      let (m', ms', r') ← liftExcept (runGroup env o p mp budget none #[{ t, sh := TSh.start (p.fns[fi]!).nregs, st := .ready }] mem ms run (ftz := ftz))
      mem := m'; ms := ms'; run := r'
      if let some w := r'.cut then throw w
  let texs := texs0.map (AIRLean.Check.Texture.snapshot Concrete.bytes mem)
  let zeroOf (ty : Ty) : Option Val := (Eval.build mod Eval.zeroLeaf 32 ty).toOption
  for tgj in ← jarr (← jget c "threadgroups") do
    let tg ← dim3 tgj
    let clip (g t i : Nat) := if disp == "threads" then min t (g - i * t) else t
    let asz : Dim3 := ⟨clip grid.x tsz.x tg.x, clip grid.y tsz.y tg.y, clip grid.z tsz.z tg.z⟩
    let mut gt := gtab
    for g in tgGlobals do
      let size ← globalSize g
      let (m', ptr) := mem.alloc .threadgroup 3 size; mem := m'
      ms := ms.insert ptr.alloc (MemSh.new size false false, 3); gt := gt.insert g.name (.ptr 3 ptr)
    let mut tgArgs : Std.HashMap Nat Val := {}
    for a in ki.args do
      if a.kind == .threadgroup then
        let size ← match tgmem.getObjValD (toString (a.location.getD 0)) with | .null => pure 0 | j => jnat j
        let (m', ptr) := mem.alloc .threadgroup 3 size; mem := m'
        ms := ms.insert ptr.alloc (MemSh.new size false false, 3); tgArgs := tgArgs.insert a.index (.ptr 3 ptr)
    let o := opsM L ftz rcp? math? peers texs zeroOf
    let (p, env) := mkEnv o gt true
    let some fi := p.find? kname | throw "kernel not prepared"
    let mut ths : Array TH := #[]; let mut traced : Option Nat := none
    for z in [0:asz.z] do for y in [0:asz.y] do for x in [0:asz.x] do
      let lid : Dim3 := ⟨x, y, z⟩
      let ctx : ThreadCtx := { tg, lid, tsz := asz, dispatchTsz := tsz, tgs, grid := gridT, tidx := x + y * asz.x + z * asz.x * asz.y }
      let mut args : Array Val := #[]
      for (prm, i) in f.params.zipIdx do
        let some a := ki.args.find? (·.index == i) | throw s!"unsupported: argument {i}"
        let v ← match a.kind with
          | .builtin => match ctx.builtin (a.builtin.getD "") (mod.resolve prm.ty) with
            | .ok v => pure v | .error _ => throw s!"unsupported: builtin {a.builtin}"
          | .threadgroup => match tgArgs.get? i with | some v => pure v | none => throw "unsupported: threadgroup argument"
          | .buffer =>
            let loc := a.location.getD 0
            let some b := bindings.find? (jNat? · "index" == some loc)
              | match unbound.get? loc with | some v => pure v | none => throw s!"unsupported: unbound buffer {loc}"
            let bk ← jstr (← jget b "kind")
            if bk == "nil" then pure (.ptr (ptrAs prm.ty) ⟨0, 0⟩)
            else do
              if bk != "buffer" && bk != "bytes" && bk != "absent" then throw s!"unsupported: binding {bk}"
              let k ← jnat (← jget b "alloc")
              pure (.ptr (ptrAs prm.ty) ⟨firstId + k, if jBool b "whole" then jNat b "offset" else 0⟩)
          | .texture | .sampler | .raytracing => match handles.get? i with | some v => pure v | none => throw "unsupported: handle argument"
          | _ => match a.unused, Eval.zeroLeaf (mod.resolve prm.ty) with
            | true, some z => pure z | _, _ => throw s!"unsupported: argument kind {repr a.kind}"
        args := args.push v
      let t ← match start p ctx fi args with | .ok t => pure t | .error e => throw s!"unsupported: start {repr e}"
      if traceTh == some (tg, lid) then traced := some ths.size
      ths := ths.push { t, sh := TSh.start (p.fns[fi]!).nregs, st := .ready }
    let tr := run.trace
    let (m', ms', r') ← liftExcept (runGroup env o p mp budget traced ths mem ms { run with trace := if traced.isSome then #[] else tr }
      annotated.contains (fun fn i => fn != fi || unboundParams.contains i) (!unboundParams.isEmpty)
      ftz peers slots texs zeroOf math?.isSome ga)
    mem := m'; ms := ms'; run := if traced.isSome then r' else { r' with trace := tr }
    if run.cut.isSome then return run
  return run

def errorStatus (e : String) : String :=
  if e.startsWith "unsupported: " || e == "step budget" then "unsupported" else "error"

def jsonOf (dir : String) : Except String Run → Json
  | .ok run =>
    Json.mkObj [("case", dir), ("status", "ok"),
      ("findings", Json.arr (run.order.map fun (k, l) =>
        Json.mkObj [("kind", k), ("line", l),
          ("tier", match run.findings.get? (k, l) with | some .definite => "definite" | _ => "suspect")])),
      ("trace", Json.arr (run.trace.map fun (l, t) => if t.isEmpty then Json.arr #[l] else Json.arr #[l, t])),
      ("cut", jOptStr run.cut), ("unknown", jOptStr run.unknown)]
  | .error e => Json.mkObj [("case", dir), ("status", errorStatus e), ("reason", e)]

theorem run_add_definite_mono (r : Run) (f : Finding) (k : String × Nat)
    (h : r.findings.get? k = some .definite) : (r.add f).findings.get? k = some .definite := by
  have step (hcur : r.findings.get? (f.kind, f.line) ≠ some .definite) :
      (r.findings.insert (f.kind, f.line) f.tier).get? k = some .definite := by
    have hne : ((f.kind, f.line) == k) = false := beq_false_of_ne fun e => hcur (by rw [e]; exact h)
    simpa [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert, hne] using h
  unfold Run.add
  cases hcur : r.findings.get? (f.kind, f.line) with
  | none => exact step (fun e => by rw [hcur] at e; cases e)
  | some t => cases t with
    | definite => exact h
    | suspect =>
      dsimp only; split
      · exact step (fun e => by rw [hcur] at e; cases e)
      · exact h

theorem run_add_definite_requires_definite (r : Run) (f : Finding) (k : String × Nat)
    (h : (r.add f).findings.get? k = some .definite) :
    r.findings.get? k = some .definite ∨ (k = (f.kind, f.line) ∧ f.tier = .definite) := by
  have ins (hi : (r.findings.insert (f.kind, f.line) f.tier).get? k = some .definite) :
      r.findings.get? k = some .definite ∨ (k = (f.kind, f.line) ∧ f.tier = .definite) := by
    simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hi
    by_cases e : (f.kind, f.line) = k
    · exact Or.inr ⟨e.symm, by simpa [e] using hi⟩
    · exact Or.inl (by simpa [Std.HashMap.get?_eq_getElem?, beq_false_of_ne e] using hi)
  unfold Run.add at h
  cases hcur : r.findings.get? (f.kind, f.line) with
  | none => rw [hcur] at h; exact ins h
  | some t => cases t with
    | definite => rw [hcur] at h; exact Or.inl h
    | suspect =>
      rw [hcur] at h; dsimp only at h; split at h
      · exact ins h
      · exact Or.inl h

theorem jsonOf_error_not_ok (dir e : String) :
    (jsonOf dir (.error e)).getObjValAs? String "status" ≠ .ok "ok" := by
  have h : ∀ s : String, (Json.mkObj [("case", dir), ("status", s), ("reason", e)]).getObjValAs? String "status" = .ok s := fun _ => rfl
  simp only [jsonOf, h, errorStatus]; split <;> simp

end MonitorCheck
