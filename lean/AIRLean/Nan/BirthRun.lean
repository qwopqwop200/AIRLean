import Lean.Data.Json
import AIRLean.IR.Dump
import AIRLean.JsonUtil
import AIRLean.Nan.Run
import AIRLean.Nan.ShadowRun

/-!
# Where a NaN or Inf is made

Observer for `airlean nan-origin --instr`: tracks per-register/per-byte exactness taint and
records the first `maxBirths` AIR lines producing a NaN or Inf lane from finite operands.
-/

namespace AIRLean.Nan.BirthRun
open Lean AIRLean.IR AIRLean.Sem AIRLean.Sem.Eval AIRLean.Nan.Run
open AIRLean.Nan.ShadowRun (toF64 decodeK dimJ collKey threadJ)

def maxBirths : Nat := 8

structure Birth where
  line : Nat
  count : Nat := 1
  tg : Dim3
  lid : Dim3
  opName : String
  callee : String
  kind : Option FKind
  operands : Array Val
  result : Val
  exact : Bool
  fast : Bool := false

structure G where
  size : Ty → Nat
  gen : Std.HashMap Nat (Array (Nat × Nat)) := {}
  fresh : Nat → Bool
  mem : Std.HashMap Nat ByteArray := {}
  births : Array Birth := #[]
  seen : Std.HashMap Nat Nat := {}
  coll : Std.HashMap (Array Nat) Bool := {}
  collNonfin : Std.HashMap (Array Nat) Bool := {}
  callFlags : Std.HashMap Nat Flags := {}

inductive Tag where
  | t | coll (k : Array Nat)
  deriving Inhabited

def G.isT (g : G) : Tag → Bool
  | .t => true
  | .coll k => g.coll.getD k false

structure T where
  fs : Frames Tag := [{}]
  runs : Std.HashMap Nat Nat := {}
  deriving Inhabited

def ptrAt : Val → Option (Nat × Nat)
  | .ptr _ q => if q.off < 0 then none else some (q.alloc, q.off.toNat)
  | _ => none

def G.byte (g : G) (a i : Nat) : Bool :=
  let stored := match g.mem.get? a with
    | some f => if i < f.size then f.get! i != 0 else g.fresh a
    | none => g.fresh a
  stored || (g.gen.getD a #[]).any fun (lo, hi) => lo ≤ i && i < hi

def G.tainted (g : G) (p : Val) (n : Nat) : Bool :=
  (ptrAt p).any fun (a, o) => (List.range n).any fun i => g.byte a (o + i)

def G.put (g : G) (a o : Nat) (bs : Array Bool) : G :=
  let d : UInt8 := if g.fresh a then 1 else 0
  let mem := g.mem; let g := { g with mem := {} }
  let f := (mem.get? a).getD .empty; let mem := mem.erase a
  let n := bs.size
  let f := if o + n ≤ f.size then f else f ++ ByteArray.mk (Array.replicate (o + n - f.size) d)
  let f := (List.range n).foldl (fun f i => f.set! (o + i) (if bs[i]! then 1 else 0)) f
  { g with mem := mem.insert a f }

def G.mark (g : G) (p : Val) (n : Nat) (b : Bool) : G :=
  (ptrAt p).elim g fun (a, o) => g.put a o (Array.replicate n b)

def G.copy (g : G) (dst src : Val) (n : Nat) : G :=
  match ptrAt dst, ptrAt src with
  | some (a, o), some (b, so) => g.put a o ((Array.range n).map fun i => g.byte b (so + i))
  | _, _ => g

def intOf : Val → Option Nat
  | .int _ b => some b.toNat
  | _ => none

def callFlagsOf (mod : IR.Module) : Std.HashMap Nat Flags := Id.run do
  let mut flags : Std.HashMap Nat Flags := {}
  for f in mod.functions do
    for b in f.blocks do
      for i in b.instrs do
        if i.op matches .call .. && !i.flags.isEmpty then
          flags := flags.insert i.line i.flags
  return flags

def hasFastMathFlag (fl : Flags) : Bool :=
  fl.contains "fast" || fl.contains "arcp" || fl.contains "afn"

private def floatOfTy (t : Ty) : Option FKind :=
  match laneOf t with | .float k => some k | _ => none

def birthOp (op : POp) (callFlags : Flags := []) : Option (String × String × Option FKind × Bool) :=
  match op with
  | .fbin op fl k _ _ =>
    let isFast := op == .fdiv && hasFastMathFlag fl
    (·, "", some k, isFast) <$> match op with
      | .fadd => some "fadd" | .fsub => some "fsub" | .fmul => some "fmul" | .fdiv => some "fdiv"
      | .frem => some "frem" | _ => none
  | .cast op _ _ dst _ _ =>
    (·, "", floatOfTy dst, false) <$> match op with
      | .fptrunc => some "fptrunc" | .sitofp => some "sitofp" | .uitofp => some "uitofp" | _ => none
  | .ext name rty _ =>
    if name.startsWith "air.load_private_tensor." then none
    else some ("call", name, floatOfTy rty, name.startsWith "air.fast_" || hasFastMathFlag callFlags)
  | _ => none

private def nonfiniteAux (fuel : Nat) (v : Val) : Bool :=
  match fuel with
  | 0 => false
  | fuel + 1 =>
    match v with
    | .flt k b => !(decodeK k b matches .num _)
    | .vec es => es.any (nonfiniteAux fuel)
    | _ => false

def nonfinite (v : Val) : Bool := nonfiniteAux 10000 v

def G.birth (g : G) (s : Step) (inst callee : String) (kind : Option FKind) (exact : Bool)
    (fast : Bool := false) : G :=
  match g.seen.get? s.ins.line with
  | some i => { g with births := g.births.modify i fun b => { b with count := b.count + 1 } }
  | none =>
    let b : Birth := { line := s.ins.line, tg := s.ctx.tg, lid := s.ctx.lid, opName := inst,
                       callee, kind, operands := s.vals, result := s.res, exact, fast }
    { g with seen := g.seen.insert s.ins.line g.births.size, births := g.births.push b }

private def atomicMemInfo (g : G) (name : String) (rty : Ty) (vals : Array Val) :
    Bool × Bool × Val × Nat :=
  if GroupEval.isCoherentLoad name then (false, false, vals.getD 0 default, g.size rty)
  else if GroupEval.isCoherentStore name then
    (true, true, vals.getD 1 default, ((vals[0]?.bind GroupEval.valTyOf).map g.size).getD 0)
  else
    let parts := name.splitOn "."; let op := parts[3]?.getD ""; let tyS := parts.getLastD ""
    let n := match GroupEval.fkindOf tyS, GroupEval.vecAtomicTy? tyS with
      | some k, _ => k.bits / 8
      | _, some (vn, .float k) => vn * (k.bits / 8)
      | _, some (vn, .int w) => vn * ((w + 7) / 8)
      | _, _ =>
        if tyS.startsWith "i" then ((tyS.drop 1).toString.toNat?.map (fun w => (w + 7) / 8)).getD (g.size rty)
        else g.size rty
    (op != "load", op == "store", vals.getD 0 default, n)

def obs : Obs T G where
  init := {}
  full g := g.births.size ≥ maxBirths
  tgStart g := { g with mem := g.mem.filter fun a _ => !g.fresh a }
  memTainted g p n := g.tainted p n
  memMark g p n b := g.mark p n b
  argsTainted g th s := (opnds s.ins.op).any (fun x => (th.fs.opnd? x).any g.isT) || s.vals.any hasUndef
  step g th s :=
    let ops := opnds s.ins.op
    let anyT := ops.any fun x => (th.fs.opnd? x).any g.isT
    let ret := match s.ins.op with | .ret (some x) => th.fs.opnd? x | _ => none
    let fs := th.fs.track s (ops.map th.fs.opnd?) ret
    let g := match birthOp s.ins.op (g.callFlags.getD s.ins.line []) with
      | some (inst, callee, kind, isFast) =>
        if s.ins.dst == 0 || s.ev || s.res matches .undef .label then g
        else
          let birth? : Option (Val × Option FKind × Bool) := match PackedFloat.packedOpInfo? callee with
            | some (true, _, fmt) =>
              (PackedFloat.decodePackedVal? fmt s.res).map fun dec => (Val.vec dec, some .float, s.vals.any nonfinite)
            | some (false, _, fmt) =>
              some (s.res, kind, (s.vals[0]? >>= PackedFloat.decodePackedVal? fmt).any (·.any nonfinite))
            | none => some (s.res, kind, s.vals.any nonfinite)
          match birth? with
          | some (rv, k, inNonfin) =>
            if nonfinite rv && !inNonfin then g.birth { s with res := rv } inst callee k (!anyT) isFast else g
          | none => g
      | none => g
    let v (i : Nat) : Val := s.vals.getD i default
    let plain := s.approx || s.undef || anyT || s.vals.any hasUndef
    let tag (b : Bool) : Option Tag := if b then some .t else none
    let (g, th, t) : G × T × Option Tag := match s.ins.op with
      | .load ty _ _ => (g, th, tag (anyT || g.tainted (v 0) (g.size ty)))
      | .store ty _ _ _ => (g.mark (v 1) (g.size ty) (anyT || hasUndef (v 0)), th, none)
      | .ext name _ _ =>
        if name.startsWith "llvm.memcpy" || name.startsWith "llvm.memmove" then
          ((intOf (v 2)).elim g (g.copy (v 0) (v 1)), th, none)
        else if name.startsWith "llvm.memset" then
          ((intOf (v 2)).elim g fun n => g.mark (v 0) n (anyT || s.vals.any hasUndef), th, none)
        else (g, th, tag plain)
      | .atomicrmw _ _ ty _ _ | .cmpxchg _ _ _ ty _ _ _ =>
        let g := if anyT then g.mark (v 0) (g.size ty) true else g
        (g, th, tag (anyT || g.tainted (v 0) (g.size ty)))
      | .sync (.atomic name) rty _ _ =>
        let (writes, isPlainStore, ptr, n) := atomicMemInfo g name rty s.vals
        let oldT := g.tainted ptr n; let inT := anyT || s.vals.any hasUndef
        let g := if isPlainStore then g.mark ptr n inT else if writes && inT then g.mark ptr n true else g
        let g := if (name.splitOn ".")[3]? == some "cmpxchg" && (inT || oldT) then g.mark (v 1) n true else g
        (g, th, if isPlainStore then none else tag (anyT || oldT))
      | .sync (.simd _ _) _ _ _ =>
        let n := th.runs.getD s.ins.line 0
        let k := collKey s.ctx s.ins.line n
        ({ g with coll := g.coll.insert k (g.coll.getD k false || plain),
                  collNonfin := g.collNonfin.insert k (g.collNonfin.getD k false || s.vals.any nonfinite) },
          { th with runs := th.runs.insert s.ins.line (n + 1) }, some (.coll k))
      | _ => (g, th, tag plain)
    let fs := if s.ins.dst == 0 || s.ins.op matches .call .. then fs else fs.set s.ins.dst t
    (g, { th with fs })
  collResult g th s res :=
    match s.ins.op with
    | .sync (.simd op _) rty _ _ =>
      if op.startsWith "air.simdgroup_matrix_8x8_multiply_accumulate" then
        let k := collKey s.ctx s.ins.line ((th.runs.getD s.ins.line 1) - 1)
        if nonfinite res && !g.collNonfin.getD k false then
          (g.birth { s with res } "call" op (floatOfTy rty) (!g.coll.getD k false), th)
        else (g, th)
      else (g, th)
    | _ => (g, th)
  tensorResult g th s name reads pairs dstFk readTainted :=
    if reads.any nonfinite then (g, th)
    else match pairs.find? fun (v, _) => nonfinite v with
      | some (badV, _) => (g.birth { s with vals := reads.extract 0 4, res := badV } "call" name dstFk (!readTainted), th)
      | none => (g, th)

/-! ## Output -/

private def valJsonAux (fuel : Nat) (v : Val) : Json :=
  match fuel with
  | 0 => .null
  | fuel + 1 =>
    match v with
    | .flt k b => Json.arr #["f", (toF64 k b).toBits.toNat]
    | .int _ b => Json.arr #["i", b.toNat]
    | .vec es => Json.arr (es.map (valJsonAux fuel))
    | _ => .null

def valJson (v : Val) : Json := valJsonAux 10000 v

def kindJson (k : Option FKind) : Json := AIRLean.JsonUtil.jOpt (Json.str ∘ AIRLean.IR.Dump.fkind) k

def G.json (g : G) : Json :=
  Json.arr (g.births.map fun b =>
    let base := [("line", Json.num b.line), ("count", Json.num b.count),
      ("thread", threadJ b.tg b.lid), ("inst", Json.str b.opName),
      ("callee", Json.str b.callee), ("kind", kindJson b.kind),
      ("operands", Json.arr (b.operands.map valJson)),
      ("result", valJson b.result), ("exact", Json.bool b.exact)]
    Json.mkObj (if b.fast then base ++ [("fast", Json.bool true)] else base))

end AIRLean.Nan.BirthRun
