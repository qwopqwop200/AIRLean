import AIRLean.Prove.Exec

/-! # Symbolic byte codec for scalars, vectors, arrays, and structs -/

namespace AIRLean.Prove
open AIRLean.Symb AIRLean.IR AIRLean.Sem

abbrev DM := StateT Dag (Except String)

def dm (f : Dag → Dag × Arg) : DM Arg := modifyGet fun d => let (d, a) := f d; (a, d)

def concatBytes (bs : Array Arg) : DM Arg :=
  (List.range (bs.size - 1)).foldlM (fun acc i => dm (·.concat 8 (8 * (i + 2)) bs[i + 1]! acc)) bs[0]!

def bytesOf (aw n : Nat) (x : Arg) : DM (Array Arg) := do
  let z ← if aw < 8 * n then dm (·.zext aw (8 * n) x) else pure x
  let w := max aw (8 * n)
  pure (← (List.range n).mapM fun i => dm (·.extract w (8 * i) 8 z)).toArray

def scalarOf (ty : Ty) : Option (Nat × (Arg → DM SV)) :=
  match ty with
  | .int w => if okW w then let n := (w + 7) / 8; some (n, fun x => do pure (.int w (← dm (·.extract (8 * n) 0 w x)))) else none
  | .float k => if k == .double then none else some (k.bits / 8, fun x => pure (.flt k x))
  | _ => none

def copyArgs (dst src : Array Arg) (off : Nat) : Array Arg :=
  (List.range src.size).foldl (fun a i => a.set! (off + i) src[i]!) dst

def codecSupportedF (L : Layout) : Nat → Ty → Bool
  | 0, _ => false
  | fuel + 1, ty =>
    match L.resolve ty with
    | .int w => okW w
    | .float k => k != .double
    | .vec n e => match L.resolve e with | .int 1 => false | _ => n > 0 && (L.info e).toOption.isSome && codecSupportedF L fuel e
    | .arr n e => n > 0 && (L.info e).toOption.isSome && codecSupportedF L fuel e
    | .struct fs packed => !fs.isEmpty && (L.fieldOffsets fs packed).toOption.isSome && fs.all (codecSupportedF L fuel)
    | _ => false

def codecSize (L : Layout) (ty : Ty) : Option Nat :=
  if codecSupportedF L layoutFuel ty then
    match L.info ty with | .ok info => if info.size > 0 then some info.size else none | .error _ => none
  else none

def isDenseF (L : Layout) : Nat → Ty → Bool
  | 0, _ => false
  | fuel + 1, ty =>
    match L.resolve ty with
    | .int w => okW w
    | .float k => k != .double
    | .vec n e => match L.resolve e with | .int 1 => false | _ => n > 0 && (L.info e).toOption.isSome && isDenseF L fuel e
    | .arr n e => match L.info e with | .ok ei => n > 0 && ei.size == ei.alloc && isDenseF L fuel e | .error _ => false
    | .struct fs packed =>
      match L.info ty, L.fieldOffsets fs packed with
      | .ok ti, .ok offs =>
        let rec go (cur : Nat) : List (Ty × Nat) → Bool
          | [] => cur == ti.size
          | (f, fo) :: rest => match L.info f with | .ok fi => fo == cur && isDenseF L fuel f && go (cur + fi.size) rest | .error _ => false
        !fs.isEmpty && go 0 (fs.zip offs)
      | _, _ => false
    | _ => false

def isDense (L : Layout) (ty : Ty) : Bool := isDenseF L layoutFuel ty

def decodeBytesF (L : Layout) : Nat → Ty → Array Arg → Nat → DM SV
  | 0, _, _, _ => throw "load: type nesting too deep"
  | fuel + 1, ty, bs, off =>
    match L.resolve ty with
    | .int w => do
      unless okW w do throw "load: integer width"
      let n := (w + 7) / 8
      unless off + n ≤ bs.size do throw "load: leaf out of bounds"
      let raw ← concatBytes ((Array.range n).map fun i => bs.getD (off + i) (.imm 0))
      pure (.int w (← dm (·.extract (8 * n) 0 w raw)))
    | .float k => do
      if k == .double then throw "load: double"
      let n := k.bits / 8
      unless off + n ≤ bs.size do throw "load: leaf out of bounds"
      pure (.flt k (← concatBytes ((Array.range n).map fun i => bs.getD (off + i) (.imm 0))))
    | .vec n e => do
      match L.resolve e with
      | .int 1 => throw "load: <N x i1> vector"
      | _ =>
        let .ok ei := L.info e | throw "load: vector element layout"
        pure (.vec (← (List.range n).mapM fun i => decodeBytesF L fuel e bs (off + i * ei.size)))
    | .arr n e => do
      let .ok ei := L.info e | throw "load: array element layout"
      pure (.agg (← (List.range n).mapM fun i => decodeBytesF L fuel e bs (off + i * ei.alloc)))
    | .struct fs packed => do
      let .ok offs := L.fieldOffsets fs packed | throw "load: struct layout"
      pure (.agg (← (fs.zip offs).mapM fun (f, fo) => decodeBytesF L fuel f bs (off + fo)))
    | _ => throw "load of an unsupported type"

def decodeBytes (L : Layout) (ty : Ty) (bs : Array Arg) : DM SV := decodeBytesF L layoutFuel ty bs 0

def encodeBytesF (L : Layout) : Nat → Ty → SV → Array Arg → Nat → DM (Array Arg)
  | 0, _, _, _, _ => throw "store: type nesting too deep"
  | fuel + 1, ty, v, dst, off =>
    match L.resolve ty, v with
    | .int w, .int w' x => do
      unless w == w' && okW w do throw "store width"
      let n := (w + 7) / 8; pure (copyArgs dst (← bytesOf w n x) off)
    | .float k, .flt k' x => do
      unless k == k' && k != .double do throw "store format"
      let n := k.bits / 8; pure (copyArgs dst (← bytesOf k.bits n x) off)
    | .vec n e, .vec es => do
      match L.resolve e with
      | .int 1 => throw "store: <N x i1> vector"
      | _ =>
        unless es.length == n do throw "store: vector length"
        let .ok ei := L.info e | throw "store: vector element layout"
        (List.range n).foldlM (fun acc i => encodeBytesF L fuel e es[i]! acc (off + i * ei.size)) dst
    | .arr n e, .agg es => do
      unless es.length == n do throw "store: array length"
      let .ok ei := L.info e | throw "store: array element layout"
      (List.range n).foldlM (fun acc i => encodeBytesF L fuel e es[i]! acc (off + i * ei.alloc)) dst
    | .struct fs packed, .agg es => do
      unless es.length == fs.length do throw "store: struct arity"
      let .ok offs := L.fieldOffsets fs packed | throw "store: struct layout"
      (fs.zip (offs.zip es)).foldlM (fun acc (f, fo, ev) => encodeBytesF L fuel f ev acc (off + fo)) dst
    | _, _ => throw "store of a value of another type"

def encodeBytes (L : Layout) (ty : Ty) (v : SV) (n : Nat) : DM (Array Arg) :=
  encodeBytesF L layoutFuel ty v (Array.replicate n (.imm 0)) 0

end AIRLean.Prove
