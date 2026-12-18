import AIRLean.Prove.Exec

/-!
# Symbolic byte codec for scalars, vectors, arrays, and structs

Extends prove mode's memory load/store path from scalars (`scalarOf`/`storeBytes`) to arbitrary
composite values whose layout is known (`Layout.info`, `Layout.fieldOffsets`):
- `float2`/`float3`/`float4`, `half2`/`half4`, `uint2`/`uint4`, etc. (`.vec n e`, `e ≠ i1`);
- fixed-size arrays (`.arr n e`);
- packed and naturally-aligned structs (`.struct fs packed`).

`encodeBytes` mirrors `Sem.Layout.writeF` (writing scalar leaf bytes into a zero-initialised
byte array at each element/field offset) and `decodeBytes` mirrors `Sem.Layout.readF`.
`isDense` checks that every byte in `[0, size)` is covered by a leaf (no padding gaps), which
private `alloca` stores require so every byte of `SAlloc` stays `stInit`.
-/

namespace AIRLean.Prove
open AIRLean.Symb AIRLean.IR AIRLean.Sem

/-- `DM` state monad over the symbolic `Dag`. -/
abbrev DM := StateT Dag (Except String)

def dm (f : Dag → Dag × Arg) : DM Arg := modifyGet fun d => let (d, a) := f d; (a, d)

/-- The value of `n` bytes from `bs` (least significant first) as an `8 n`-bit node. -/
def concatBytes (bs : Array Arg) : DM Arg :=
  (List.range (bs.size - 1)).foldlM (fun acc i => dm (·.concat 8 (8 * (i + 2)) bs[i + 1]! acc))
    bs[0]!

/-- Bytes of a value to store: `n` bytes of the `aw`-bit node `x` (zero-extended). -/
def bytesOf (aw n : Nat) (x : Arg) : DM (Array Arg) := do
  let z ← if aw < 8 * n then dm (·.zext aw (8 * n) x) else pure x
  let w := max aw (8 * n)
  pure (← (List.range n).mapM fun i => dm (·.extract w (8 * i) 8 z)).toArray

/-- A scalar type's size and how its bytes become a value. -/
def scalarOf (ty : Ty) : Option (Nat × (Arg → DM SV)) :=
  match ty with
  | .int w =>
    if okW w then
      let n := (w + 7) / 8
      some (n, fun x => do pure (.int w (← dm (·.extract (8 * n) 0 w x))))
    else none
  | .float k =>
    if k == .double then none else
    let n := k.bits / 8
    some (n, fun x => pure (.flt k x))
  | _ => none

/-- Write `src` into `dst` starting at byte offset `off`. -/
def copyArgs (dst src : Array Arg) (off : Nat) : Array Arg :=
  (List.range src.size).foldl (fun a i => a.set! (off + i) src[i]!) dst

/-- Whether a type is supported by the symbolic byte codec (fuel-bounded, matching `Layout.readF`). -/
def codecSupportedF (L : Layout) : Nat → Ty → Bool
  | 0, _ => false
  | fuel + 1, ty =>
    match L.resolve ty with
    | .int w => okW w
    | .float k => k != .double
    | .vec n e =>
      match L.resolve e with
      | .int 1 => false
      | _ => n > 0 && (L.info e).toOption.isSome && codecSupportedF L fuel e
    | .arr n e =>
      n > 0 && (L.info e).toOption.isSome && codecSupportedF L fuel e
    | .struct fs packed =>
      !fs.isEmpty && (L.fieldOffsets fs packed).toOption.isSome &&
      fs.all (codecSupportedF L fuel)
    | _ => false

/-- Byte size of a codec-supported type (`Concrete.size L ty`), or `none`. -/
def codecSize (L : Layout) (ty : Ty) : Option Nat :=
  if codecSupportedF L layoutFuel ty then
    match L.info ty with
    | .ok info => if info.size > 0 then some info.size else none
    | .error _ => none
  else none

/-- Check whether every byte of `[0, (L.info ty).size)` is written by `encodeBytesF` (no padding). -/
def isDenseF (L : Layout) : Nat → Ty → Bool
  | 0, _ => false
  | fuel + 1, ty =>
    match L.resolve ty with
    | .int w => okW w
    | .float k => k != .double
    | .vec n e =>
      match L.resolve e with
      | .int 1 => false
      | _ => n > 0 && (L.info e).toOption.isSome && isDenseF L fuel e
    | .arr n e =>
      match L.info e with
      | .ok ei => n > 0 && ei.size == ei.alloc && isDenseF L fuel e
      | .error _ => false
    | .struct fs packed =>
      match L.info ty, L.fieldOffsets fs packed with
      | .ok ti, .ok offs =>
        let rec go (cur : Nat) : List (Ty × Nat) → Bool
          | [] => cur == ti.size
          | (f, fo) :: rest =>
            match L.info f with
            | .ok fi => fo == cur && isDenseF L fuel f && go (cur + fi.size) rest
            | .error _ => false
        !fs.isEmpty && go 0 (fs.zip offs)
      | _, _ => false
    | _ => false

def isDense (L : Layout) (ty : Ty) : Bool := isDenseF L layoutFuel ty

/-- Decode an `SV` of type `ty` at byte offset `off` inside byte array `bs` (`Layout.readF`). -/
def decodeBytesF (L : Layout) : Nat → Ty → Array Arg → Nat → DM SV
  | 0, _, _, _ => throw "load: type nesting too deep"
  | fuel + 1, ty, bs, off =>
    match L.resolve ty with
    | .int w => do
      unless okW w do throw "load: integer width"
      let n := (w + 7) / 8
      unless off + n ≤ bs.size do throw "load: leaf out of bounds"
      let slice := (Array.range n).map fun i => bs.getD (off + i) (.imm 0)
      let raw ← concatBytes slice
      pure (.int w (← dm (·.extract (8 * n) 0 w raw)))
    | .float k => do
      if k == .double then throw "load: double"
      let n := k.bits / 8
      unless off + n ≤ bs.size do throw "load: leaf out of bounds"
      let slice := (Array.range n).map fun i => bs.getD (off + i) (.imm 0)
      pure (.flt k (← concatBytes slice))
    | .vec n e => do
      match L.resolve e with
      | .int 1 => throw "load: <N x i1> vector"
      | _ =>
        let .ok ei := L.info e | throw "load: vector element layout"
        let es ← (List.range n).mapM fun i => decodeBytesF L fuel e bs (off + i * ei.size)
        pure (.vec es)
    | .arr n e => do
      let .ok ei := L.info e | throw "load: array element layout"
      let es ← (List.range n).mapM fun i => decodeBytesF L fuel e bs (off + i * ei.alloc)
      pure (.agg es)
    | .struct fs packed => do
      let .ok offs := L.fieldOffsets fs packed | throw "load: struct layout"
      let es ← (fs.zip offs).mapM fun (f, fo) => decodeBytesF L fuel f bs (off + fo)
      pure (.agg es)
    | _ => throw "load of an unsupported type"

def decodeBytes (L : Layout) (ty : Ty) (bs : Array Arg) : DM SV :=
  decodeBytesF L layoutFuel ty bs 0

/-- Write the bytes of `v : ty` into byte array `dst` starting at `off` (`Layout.writeF`). -/
def encodeBytesF (L : Layout) : Nat → Ty → SV → Array Arg → Nat → DM (Array Arg)
  | 0, _, _, _, _ => throw "store: type nesting too deep"
  | fuel + 1, ty, v, dst, off =>
    match L.resolve ty, v with
    | .int w, .int w' x => do
      unless w == w' && okW w do throw "store width"
      let n := (w + 7) / 8
      let bs ← bytesOf w n x
      pure (copyArgs dst bs off)
    | .float k, .flt k' x => do
      unless k == k' && k != .double do throw "store format"
      let n := k.bits / 8
      let bs ← bytesOf k.bits n x
      pure (copyArgs dst bs off)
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

/-- Encode `v : ty` into an `n`-byte array (`Layout.encode`). -/
def encodeBytes (L : Layout) (ty : Ty) (v : SV) (n : Nat) : DM (Array Arg) :=
  encodeBytesF L layoutFuel ty v (Array.replicate n (.imm 0)) 0

end AIRLean.Prove
