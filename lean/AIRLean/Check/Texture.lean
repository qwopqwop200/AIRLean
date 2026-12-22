import AIRLean.Rec.Cert
import AIRLean.Sem.GroupEval

/-!
# Textures in the witness replay

The interpreter models textures (`tests/sem_ref/texture.py`, docs/apple-gpu.md 8); the replay
(`Check/Replay.lean`) models the part a fault, race or other claim can rest on:

* **Handles.** A texture or sampler argument is a pointer to an allocation of no bytes of its own
  (`texture(i)`, `sampler(i)`); the kernel only hands it to `air.*texture*` calls, which the
  scheduler sees as calls with a shared pointer (`ThreadEvent.call`). `answer` answers them;
  any other call with a handle among its operands is "cannot check". `air.get_read_sampler()`
  (no operands) is a null constant pointer (`samplerOps`), as the interpreter's 0.
* **Queries** (`get_width`, `get_height`, `get_depth` with a mip level, `get_num_mip_levels`,
  `get_array_size`, `is_null_texture`) are exact from the recording's entry for the texture's
  index (`texture.setup`, `_query`): an extent at level `l` is `max 1 (size >>> l)`; a level at or
  past the mip count, or one that is poison or undef, gives an unknown value.
* **Reads** give an unknown value (poison of the result type: the thread `chose`), except a texel
  of a read-only 2D texture made from a buffer the launch binds (`back`, `texture._place`), in
  bounds, of a format whose read is a plain copy of the texel's channels: 8-, 16- and 32-bit
  integers read as `uint` / `int` (zero- or sign-extended), `R*32Float` read as `float` and
  `R*16Float` read as `half` (bits kept, MEASURED: tests/sem/test_sem_texture_hw.py). Its bytes are
  read through the scheduler (one load of the texel), and the value is known only when they
  are all initialised and still the bytes the backing span held at the launch's start
  (`snapshot`): a texel the launch wrote is unknown, as in the interpreter (no texture fence
  orders a plain store before a texture read). Missing channels read 0, alpha 1. A buffer that
  may hold pointers the host stored gives no backing (the replay's bytes there are its own
  pointer encoding), and in the run after a store the replay drops every texel is unknown, as
  every load (`Replay.rgo`).
* **Writes** change nothing the replay reads: a texture's own memory is read only through texture
  reads, which are unknown. A writable texture made from a buffer the launch reaches (a binding
  or a stored pointer's target) would change that buffer's bytes: such a launch is "cannot
  check" (`make`).
* **Sample and gather** give an unknown value (filtering is not modelled); `fence` does nothing.
* Not modelled ("cannot check", as the interpreter stops): an unbound texture or one a Metal 4
  argument table binds (no type recorded), a read or write whose texture type, pixel format or
  shader type is not the interpreter's (`texture.TYPES`, `FORMATS`, `COMPATIBLE`), a nonzero texel
  offset, depth and cube textures, a handle that is poison or undef.

**Faults.** The answer has no fault: an access out of range (coordinate, mip level, slice) is
defined since MSL 2.2 (writes ignored, reads 0), which the interpreter reports as SUSPECT, never
as a fault a certificate claims. So the replay confirms no texture fault and refutes no claim on
a texture's value; an out-of-range exact read is unknown (`read`).

**Assumption.** A texture made from a buffer shares only that buffer's bytes (`buffer`,
`buffer_offset`, `bytes_per_row` of the recording); textures placed in a heap over a buffer's
memory are not recorded and not modelled (the interpreter's model too).
-/

namespace AIRLean.Check.Texture
open Lean AIRLean.IR AIRLean.Sem AIRLean.Rec AIRLean.Rec.Cert

/-! ## Formats and types (`texture.FORMATS`, `TYPES`, `ELEMS`, `COMPATIBLE`) -/

inductive Chan where
  | unorm | snorm | uint | sint | float
  deriving BEq, Repr

/-- A pixel format: channels, channel kind, bits per channel, BGRA channel swap, sRGB transfer. -/
structure Format where
  n : Nat
  kind : Chan
  bits : Nat
  bgra : Bool := false
  srgb : Bool := false
  deriving BEq, Repr

/-- The `MTLPixelFormat`s the interpreter models (`texture.FORMATS` + macOS BGRA/sRGB/depth). -/
def format? (f : Nat) : Option Format :=
  match f with
  | 11 => some ⟨1, .unorm, 8, false, true⟩   -- R8Unorm_sRGB
  | 31 => some ⟨2, .unorm, 8, false, true⟩   -- RG8Unorm_sRGB
  | 71 => some ⟨4, .unorm, 8, false, true⟩   -- RGBA8Unorm_sRGB
  | 80 => some ⟨4, .unorm, 8, true, false⟩   -- BGRA8Unorm
  | 81 => some ⟨4, .unorm, 8, true, true⟩    -- BGRA8Unorm_sRGB
  | 250 => some ⟨1, .unorm, 16, false, false⟩ -- Depth16Unorm
  | 252 => some ⟨1, .float, 32, false, false⟩ -- Depth32Float
  | _ =>
    let ch : List (Nat × Nat) := [(1, 0), (2, 1), (4, 2)]
    ch.findSome? fun (n, i) =>
      let b8 := [0, 20, 60][i]!
      let b16 := [20, 60, 110][i]!
      let b32 := [53, 103, 123][i]!
      if f == 10 + b8 then some ⟨n, .unorm, 8, false, false⟩ else if f == 12 + b8 then some ⟨n, .snorm, 8, false, false⟩
      else if f == 13 + b8 then some ⟨n, .uint, 8, false, false⟩ else if f == 14 + b8 then some ⟨n, .sint, 8, false, false⟩
      else if f == b16 then some ⟨n, .unorm, 16, false, false⟩ else if f == b16 + 2 then some ⟨n, .snorm, 16, false, false⟩
      else if f == b16 + 3 then some ⟨n, .uint, 16, false, false⟩ else if f == b16 + 4 then some ⟨n, .sint, 16, false, false⟩
      else if f == b16 + 5 then some ⟨n, .float, 16, false, false⟩
      else if f == b32 then some ⟨n, .uint, 32, false, false⟩ else if f == b32 + 1 then some ⟨n, .sint, 32, false, false⟩
      else if f == b32 + 2 then some ⟨n, .float, 32, false, false⟩
      else none

/-- Bytes per texel. -/
def Format.bpp (f : Format) : Nat := f.n * (f.bits / 8)

/-- AIR texture type (the name's suffix) → `MTLTextureType`, coordinate dimensions, arrayed. -/
def type? : String → Option (Nat × Nat × Bool)
  | "1d" => some (0, 1, false) | "1d_array" => some (1, 1, true) | "2d" => some (2, 2, false)
  | "2d_array" => some (3, 2, true) | "2d_ms" => some (4, 2, false)
  | "cube" => some (5, 2, true) | "cube_array" => some (6, 2, true)
  | "3d" => some (7, 3, false) | "2d_ms_array" => some (8, 2, true) | "buffer_1d" => some (9, 1, false)
  | _ => none

/-- Split an AIR texture/depth intrinsic stem (`read_texture_2d`, `read_depth_2d`, `get_width_texture_cube`)
into `(op, typeName, isDepth)`. -/
def splitTexName (head : String) : String × String × Bool :=
  match head.splitOn "_texture_" with
  | [o, t] => (o, t, false)
  | _ => match head.splitOn "_depth_" with
    | [o, t] => (o, t, true)
    | _ => (head, "", false)

/-- The shader element type a read or write names (`.v4f32` float, `.v4f16` half, `.u.v4i32`
uint, `.s.v4i32` int, and scalar `.f32`/`.f16` for depth reads). -/
inductive Shader where
  | float | half | uint | int
  deriving BEq, Repr

def shader? (sign last : String) : Option Shader :=
  match sign, last with
  | "", "v4f32" | "", "f32" => some .float
  | "", "v4f16" | "", "f16" => some .half
  | "u", "v4i32" => some .uint | "s", "v4i32" => some .int
  | _, _ => none

/-- Can a texture of channel kind `k` be read or written as shader type `s`? -/
def compatible (k : Chan) (s : Shader) : Bool :=
  match k with
  | .unorm | .snorm | .float => s == .float || s == .half
  | .uint => s == .uint
  | .sint => s == .int

/-! ## The launch's textures -/

/-- A texture or sampler argument of the launch. -/
structure Tex where
  /-- The allocation of the handle the kernel gets (no bytes). -/
  alloc : Nat
  /-- The texture binding index (`[[texture(idx)]]`). -/
  idx : Nat := 0
  name : String
  sampler : Bool := false
  /-- The recording has an entry for its index (a texture is bound). -/
  bound : Bool := false
  /-- The entry gives the texture's description (not only its index, as a Metal 4 argument
  table does). -/
  described : Bool := false
  type : Nat := 0
  fmt : Nat := 0
  /-- Width, height, depth. -/
  size : Array Nat := #[0, 0, 0]
  mips : Nat := 1
  slices : Nat := 1
  samples : Nat := 1
  /-- A 2D texture made from a buffer the launch binds: where texel (0, 0) is, bytes per
  row, and (for read-only textures) the bytes of its span at the launch's start, all initialised (`snapshot`). -/
  back : Option (Group.Loc × Nat × ByteArray) := none
  /-- True when bound with write or read_write access (writes store into `back`). -/
  writable : Bool := false
  deriving Inhabited

/-- The extent of axis `k` at mip level `lod`. -/
def Tex.extent (t : Tex) (lod k : Nat) : Nat := max 1 (t.size.getD k 0 >>> lod)

/-- Total addressable slices: `6 * slices` for cube (type 5) and cube-array (type 6), else `slices`. -/
def Tex.sliceCount (t : Tex) : Nat := if t.type == 5 || t.type == 6 then 6 * t.slices else t.slices

/-- The textures of a launch (`texture.setup`, `_place`): `args` the texture and sampler arguments
(kernel argument, handle allocation); `line` the recording line (its `textures`); `views` the
allocations of the bound `MTLBuffer`s (buffer id, allocation, address space, offset of the
buffer's byte 0 in the allocation, allocation size); `reached` the buffer ids the launch can
reach (bound or a stored pointer's target); `fixed` those that may hold pointers the host stored
(the replay's bytes there are its own pointer encoding, not the GPU's: no backing). Throws (cannot
check) for a writable texture made from a buffer the launch reaches. -/
def make (line : Json) (args : Array (KernelArg × Nat))
    (views : Array (String × Nat × AddrSpace × Int × Nat)) (reached fixed : String → Bool) :
    Except String (Array Tex) :=
  let entries := match get? line "textures" with
    | some (.arr a) => a
    | _ => #[]
  args.mapM fun (ka, alloc) => do
    let idx := ka.location.getD 0
    if ka.kind == .sampler then return { alloc, idx, name := s!"sampler({idx})", sampler := true }
    let name := s!"texture({idx}) '{ka.name}'"
    let some e := entries.find? fun e => (get? e "index").bind natOf == some idx
      | return { alloc, idx, name }
    let some type := (get? e "type").bind natOf | return { alloc, idx, name, bound := true }
    let n (k : String) (d : Nat) : Nat := ((get? e k).bind natOf).getD d
    let isWritable := ka.access == some "write" || ka.access == some "read_write"
    let t : Tex := { alloc, idx, name, bound := true, described := true, type, fmt := n "pixel_format" 0,
                     size := #[n "width" 0, n "height" 0, n "depth" 0], mips := n "mipmap_levels" 1,
                     slices := n "array_length" 1, samples := n "sample_count" 1, writable := isWritable }
    let some (.str bid) := get? e "buffer" | return t
    let w := t.size[0]!
    let h := t.size[1]!
    let hasSwizzle := (get? e "swizzle").isSome
    let nonZeroBase := n "base_level" 0 != 0 || n "base_slice" 0 != 0
    let backed : Option Tex :=
      match format? t.fmt, (get? e "bytes_per_row").bind natOf, (get? e "buffer_offset").bind natOf with
      | some f, some bpr, some off =>
        let plainFmt := !isWritable || f.kind == .uint || f.kind == .sint ||
          (f.kind == .float && (f.bits == 16 || f.bits == 32))
        if type != 2 || t.mips != 1 || h == 0 || bpr == 0 || fixed bid || !plainFmt || hasSwizzle || nonZeroBase then none
        else
          let span := (h - 1) * bpr + w * f.bpp
          let fit := views.find? fun (b, _, _, base, size) =>
            b == bid && 0 ≤ base + off && base + off + span ≤ size
          fit.map fun (_, a, sp, base, _) =>
            { t with writable := isWritable, back := some (⟨sp, a, (base + off).toNat⟩, bpr, .empty) }
      | _, _, _ => none
    match backed with
    | some tb => return tb
    | none =>
      if isWritable && reached bid then
        throw s!"{name}: a writable texture made from buffer {bid}, whose bytes its writes change"
      return t

/-- The bytes of each backing span at the launch's start (memory `m`): a span not all
initialised gives no backing (its reads are unknown). Writable aliased textures keep their
backing location so writes store into the aliased buffer. -/
def snapshot {M : Type} (mem : Group.Mem M) (m : M) (t : Tex) : Tex :=
  if t.writable then t else
  match t.back, format? t.fmt with
  | some (l, bpr, _), some f =>
    let span := (t.size[1]! - 1) * bpr + t.size[0]! * f.bpp
    match mem.load m l span with
    | .ok bs => if bs.size == span then { t with back := some (l, bpr, bs) } else { t with back := none }
    | .error _ => { t with back := none }
  | _, _ => { t with back := none }

/-! ## The answers -/

/-- How the replay answers a texture call. -/
inductive Answer where
  /-- At once: the result (none for `void`), and whether it is a value the replay does not know
  (poison: the thread `chose`). -/
  | now (v : Option Val) (unknown : Bool)
  /-- After a load of `n` bytes at `l` (an exact texel read): the result from the bytes, if they
  give one; the unknown value `u` otherwise. -/
  | load (l : Group.Loc) (n : Nat) (u : Val) (k : ByteArray → Option Val)
  /-- A store of `bs` to `l` (an exact texel write into an aliased buffer-backed texture). -/
  | store (l : Group.Loc) (bs : ByteArray)
  /-- Not modelled: cannot check. -/
  | fail (why : String)

/-- `n` little-endian bytes of `bs` from `o`. -/
def leAt (bs : ByteArray) (o n : Nat) : Nat :=
  (List.range n).foldr (fun i acc => acc * 256 + (bs.get! (o + i)).toNat) 0

/-- The register lanes a read of the texel bytes `raw` gives, when the read is a plain copy of
the channels (`texture.decode` for those formats); none otherwise. -/
def exactLanes (f : Format) (s : Shader) (raw : ByteArray) : Option (Array Val) :=
  let w := f.bits / 8
  let ch (i : Nat) : Nat := leAt raw (i * w) w
  let pad (z one : Val) (lanes : Array Val) : Array Val :=
    lanes ++ (Array.replicate (3 - min 3 lanes.size) z) ++ (if lanes.size < 4 then #[one] else #[])
  let lanes (g : Nat → Val) : Array Val := (Array.range f.n).map g
  match f.kind, s with
  | .uint, .uint => some (pad (.int 32 0) (.int 32 1) (lanes fun i => .int 32 (UInt64.ofNat (ch i))))
  | .sint, .int =>
    some (pad (.int 32 0) (.int 32 1) (lanes fun i =>
      let c := ch i
      let v := if c ≥ 2 ^ (f.bits - 1) then c + 2 ^ 32 - 2 ^ f.bits else c
      .int 32 (UInt64.ofNat v)))
  | .float, .float =>
    if f.bits == 32 then some (pad (.flt .float 0) (.flt .float 0x3F800000) (lanes fun i => .flt .float (UInt64.ofNat (ch i))))
    else none
  | .float, .half =>
    if f.bits == 16 then some (pad (.flt .half 0) (.flt .half 0x3C00) (lanes fun i => .flt .half (UInt64.ofNat (ch i))))
    else none
  | _, _ => none

/-- A read's result of type `ty` (`{ <4 x T>, i8 }` or scalar depth `{ float, i8 }`) from its lanes. -/
def readVal (ty : Ty) (lanes : Array Val) : Option Val :=
  match ty with
  | .struct [.vec 4 _, .int 8] _ => some (.agg #[.vec lanes, .int 8 0])
  | .struct [.float _, .int 8] _ => lanes[0]?.map fun v => .agg #[v, .int 8 0]
  | _ => none

/-- The texel read answer for bytes `bs`: known when they are the `n` initialised bytes `snap`
held at the launch's start. -/
def texel (exact : ByteArray → Option Val) (snap : ByteArray) (n : Nat) (bs : ByteArray) : Option Val :=
  if bs.size == n && bs.data == snap.data then exact bs else none

/-- The integer value of `v` (none for poison, undef, anything else). -/
def intVal : Val → Option Nat
  | .int _ b => some b.toNat
  | _ => none

/-- The integer lanes of a coordinate (a scalar or a vector). -/
def lanesOf : Val → Option (Array Nat)
  | .vec es => es.mapM intVal
  | v => (intVal v).map (#[·])

/-- The signed 32-bit integer value of `v` (none for poison, undef, anything else). -/
def signedIntVal : Val → Option Int
  | .int w b =>
    let n := b.toNat
    if w > 0 && n ≥ 2 ^ (w - 1) then some ((n : Int) - (2 ^ w : Int)) else some (n : Int)
  | _ => none

/-- The signed integer lanes of a texel offset (a scalar or a vector). -/
def signedLanesOf : Val → Option (Array Int)
  | .vec es => es.mapM signedIntVal
  | v => (signedIntVal v).map (#[·])

/-- Apply a signed texel offset `off?` to unsigned coordinate `coord`. Returns `none` when any
shifted lane becomes negative (out of range). -/
def applyOffset (coord : Array Nat) (off? : Option (Array Int)) : Option (Array Nat) :=
  match off? with
  | none => some coord
  | some off =>
    (Array.range coord.size).mapM fun i =>
      let c : Int := Int.ofNat (coord.getD i 0) + off.getD i 0
      if c < 0 then none else some c.toNat

/-- Parse a texture atomic operation stem (e.g. `atomic_fetch_add_explicit` → `add`,
`atomic_load_explicit` → `load`, `atomic_store_explicit` → `store`,
`atomic_exchange_explicit` → `xchg`). -/
def texAtomicOp? : String → Option String
  | "atomic_load_explicit" => some "load"
  | "atomic_store_explicit" => some "store"
  | "atomic_exchange_explicit" => some "xchg"
  | "atomic_fetch_add_explicit" => some "add"
  | "atomic_fetch_sub_explicit" => some "sub"
  | "atomic_fetch_and_explicit" => some "and"
  | "atomic_fetch_or_explicit" => some "or"
  | "atomic_fetch_xor_explicit" => some "xor"
  | "atomic_fetch_min_explicit" | "atomic_min_explicit" => some "min"
  | "atomic_fetch_max_explicit" | "atomic_max_explicit" => some "max"
  | _ => none

/-- Argument positions (`coord`, `slice`, `offset`, `value`) of a texture atomic of kind `aop`
(`load`, `store`, or an RMW op) on texture type `tname` (`arrayed` or not) with `nargs` operands. -/
def atomicArgLayout (aop : String) (tname : String) (arrayed : Bool) (nargs : Nat) :
    Option (List (String × Nat)) :=
  let hasOff := ["2d", "2d_array", "3d"].contains tname
  if aop == "store" then
    let ps := [("value", 1), ("coord", 2)]
    let i := 3
    let (ps, i) := if arrayed then (ps ++ [("slice", i)], i + 1) else (ps, i)
    let (ps, i) := if hasOff then (ps ++ [("offset", i)], i + 1) else (ps, i)
    if i + 2 == nargs then some ps else none
  else
    let ps := [("coord", 1)]
    let i := 2
    let (ps, i) := if arrayed then (ps ++ [("slice", i)], i + 1) else (ps, i)
    let (ps, i) := if hasOff then (ps ++ [("offset", i)], i + 1) else (ps, i)
    let (ps, i) := if aop != "load" then (ps ++ [("value", i)], i + 1) else (ps, i)
    if i + 2 == nargs then some ps else none

/-- Validate a texture atomic call (`aop` from `texAtomicOp?`): format, shader type, and operand
positions. -/
def modelledAtomic (t : Tex) (aop tname : String) (quals : List String) (args : Array Val) :
    Except String (Format × Shader × List (String × Nat)) := do
  let some (mtype, _, arrayed) := type? tname | throw s!"a texture of type {tname}"
  let some f := format? t.fmt | throw s!"{t.name}: pixel format {t.fmt}, which the interpreter does not model"
  let sign := match quals.reverse with
    | _ :: s :: _ => if s == "u" || s == "s" then s else ""
    | _ => ""
  let some s := shader? sign (quals.getLast?.getD "") | throw s!"a texture atomic as {quals}"
  let some pos := atomicArgLayout aop tname arrayed args.size | throw s!"a texture atomic of {args.size} operands"
  if t.type != mtype || !compatible f.kind s || (aop != "load" && aop != "store" && s != .uint && s != .int) then
    throw s!"a texture atomic of {t.name} as {tname} {quals}, which the interpreter does not model"
  pure (f, s, pos)

section
variable (texs : Array Tex) (poisonOf : Ty → Option Val)

/-- The texture or sampler a handle value names. -/
def handle? : Val → Option Tex
  | .ptr _ q => texs.find? (·.alloc == q.alloc)
  | _ => none

/-- The unknown value of type `ty`. -/
def unknown (ty : Ty) : Answer :=
  match poisonOf ty with
  | some u => .now (some u) true
  | none => .fail "a texture call's result of a type without poison"

/-- Argument positions (coord, slice, offset, lod, value) of a read or write of `nargs`
operands of a texture of type `tname` (`texture._arg_layout`), including depth and multisample forms. -/
def argLayout (read : Bool) (tname : String) (arrayed : Bool) (nargs : Nat) (isDepth : Bool := false) :
    Option (List (String × Nat)) :=
  if isDepth && read then
    -- air.read_depth_2d.f32(tex, sampler, flags/sample, coord, offset, lod, flags)
    let i := 3
    let ps := [("coord", i)]
    let i := i + 1
    let (ps, i) := if arrayed then (ps ++ [("slice", i)], i + 1) else (ps, i)
    let (ps, i) := if ["2d", "2d_array"].contains tname then (ps ++ [("offset", i)], i + 1) else (ps, i)
    let (ps, i) := if !tname.startsWith "2d_ms" then (ps ++ [("lod", i)], i + 1) else (ps, i)
    if i + 1 == nargs then some ps else none
  else
    let i := if read then 2 else 1
    let ps := [("coord", i)]
    let i := i + 1
    let (ps, i) := if arrayed then (ps ++ [("slice", i)], i + 1) else (ps, i)
    let (ps, i) := if read && ["2d", "2d_array", "3d"].contains tname then (ps ++ [("offset", i)], i + 1) else (ps, i)
    let (ps, i) := if !read then (ps ++ [("value", i)], i + 1) else (ps, i)
    let (ps, i) := if tname != "buffer_1d" && !tname.startsWith "2d_ms" then (ps ++ [("lod", i)], i + 1) else (ps, i)
    if i + 1 == nargs then some ps else none

/-- A read or write the interpreter models (`texture.make`'s closure): the texture's format, the
shader type and the operands' positions, or why not. -/
def modelled (t : Tex) (read : Bool) (tname : String) (quals : List String) (args : Array Val)
    (isDepth : Bool := false) :
    Except String (Format × Shader × List (String × Nat)) := do
  let some (mtype, _, arrayed) := type? tname | throw s!"a texture of type {tname}"
  let some f := format? t.fmt | throw s!"{t.name}: pixel format {t.fmt}, which the interpreter does not model"
  let sign := match quals.reverse with
    | _ :: s :: _ => if s == "u" || s == "s" then s else ""
    | _ => ""
  let some s := shader? sign (quals.getLast?.getD "") | throw s!"a texture access as {quals}"
  let some pos := argLayout read tname arrayed args.size isDepth | throw s!"a texture access of {args.size} operands"
  if t.type != mtype || !compatible f.kind s then
    throw s!"an access of {t.name} as {tname} {quals}, which the interpreter does not model"
  pure (f, s, pos)

/-- Encode a single shader channel value into `f.bits` raw bits (matching `Sem.Texture.store` for
plain integer and float formats); `none` for poison, undef, or unsupported formats. -/
def encodeChannel (f : Format) (s : Shader) (v : Val) : Option Nat :=
  match f.kind, s, v with
  | .uint, .uint, .int 32 x =>
    let cap : Nat := 2 ^ f.bits - 1
    some (min cap x.toNat)
  | .sint, .int, .int 32 x =>
    if f.bits == 32 then some x.toNat else
    let sv : Int := if x ≥ 0x80000000 then (x.toNat : Int) - 2 ^ 32 else x.toNat
    let h : Int := 2 ^ (f.bits - 1)
    let clamped : Int := max (-h) (min (h - 1) sv)
    some (Int.toNat (clamped % (2 ^ f.bits : Int)))
  | .float, .float, .flt .float b =>
    if f.bits == 32 && !Sem.Float.isNaN .float b then some b.toNat else none
  | .float, .half, .flt .half b =>
    if f.bits == 16 && !Sem.Float.isNaN .half b then some b.toNat else none
  | _, _, _ => none

/-- Encode a `<4 x T>` texel value into `f.bpp` little-endian bytes for an aliased buffer texture write. -/
def encodeLanes (f : Format) (s : Shader) : Val → Option ByteArray
  | .vec vals => do
    let w := f.bits / 8
    if vals.size < f.n then none
    let cs ← (vals.extract 0 f.n).mapM (encodeChannel f s)
    pure ⟨cs.foldl (fun bs c => bs ++ (Array.range w).map fun i => (c >>> (8 * i)).toUInt8) #[]⟩
  | _ => none

/-- The answer to a read or write. -/
def access (t : Tex) (read : Bool) (tname : String) (quals : List String) (ty : Ty) (args : Array Val)
    (isDepth : Bool := false) : Answer :=
  match modelled t read tname quals args isDepth with
  | .error w => .fail w
  | .ok (f, s, pos) =>
    let arg (k : String) : Option Val := (pos.lookup k).bind (args[·]?)
    if !read then
      match t.back with
      | none => .now none false
      | some (l0, bpr, _) =>
        match ((arg "coord").bind lanesOf).map Array.toList, (arg "lod").bind intVal, arg "value" with
        | some [x, y], some lod, some val =>
          if lod != 0 then .fail s!"{t.name}: aliased buffer texture write at non-zero mip level"
          else if x < t.size[0]! && y < t.size[1]! then
            match encodeLanes f s val with
            | some bs => .store (l0.add (y * bpr + x * f.bpp)) bs
            | none => .fail s!"{t.name}: aliased buffer texture write with unknown or unsupported value"
          else .now none false
        | _, _, _ => .fail s!"{t.name}: aliased buffer texture write with unknown coordinate or lod"
    else if t.writable then unknown poisonOf ty
    else
    match t.back, (arg "coord").bind lanesOf, (arg "lod").bind intVal, poisonOf ty with
    | some (l0, bpr, snap), some rawCoord, some lod, some u =>
      let off? : Option (Option (Array Int)) := match arg "offset" with
        | none => some none
        | some ov => (signedLanesOf ov).map some
      match off?.bind (applyOffset rawCoord) with
      | some #[x, y] =>
        -- a read-only 2D texture made from a bound buffer: the texel, if in bounds
        if lod == 0 && x < t.size[0]! && y < t.size[1]! then
          let r := y * bpr + x * f.bpp
          .load (l0.add r) f.bpp u
            (texel (fun bs => (exactLanes f s bs).bind (readVal ty)) (snap.extract r (r + f.bpp)) f.bpp)
        else .now (some u) true
      | _ => .now (some u) true
    | _, _, _, _ => unknown poisonOf ty

/-- The axis a size query names. -/
def axis? : String → Option Nat
  | "width" => some 0 | "height" => some 1 | "depth" => some 2 | _ => none

/-- The answer to a size query `what` (`texture._query`). -/
def query (t : Tex) (what : String) (ty : Ty) (args : Array Val) : Answer :=
  match ty with
  | .int w =>
    let res (v : Nat) : Answer := .now (some (.int w (UInt64.ofNat v &&& mask w))) false
    let lod : Option Nat := match args[1]? with
      | some v => intVal v
      | none => some 0
    match what, axis? what, lod with
    | "num_mip_levels", _, _ => res t.mips
    | "array_size", _, _ => res t.slices
    | "num_samples", _, _ => res t.samples
    | _, some k, some l => if l < t.mips then res (t.extent l k) else unknown poisonOf ty
    | _, some _, none => unknown poisonOf ty
    | _, none, _ => .fail s!"texture query get_{what}"
  | _ => .fail s!"get_{what} of type {repr ty}"

/-- The answer to call `name` with result type `ty` and operands `args`, one of them a handle
(`texture.make`). -/
def call (name : String) (ty : Ty) (args : Array Val) : Answer :=
  let parts := name.splitOn "."
  let head := parts.getD 1 ""
  let quals := parts.drop 2
  let (op, tname, isDepth) := splitTexName head
  if parts.head? != some "air" then .fail s!"a call of {name} on a texture or sampler" else
  match args[0]?.bind (handle? texs) with
  | none => .fail s!"{name} of a texture the replay cannot identify"
  | some t =>
    if t.sampler then .fail s!"{name} of a sampler" else
    if op == "is_null" && (type? tname).isSome then
      .now (some (.int 1 (if t.bound then 0 else 1))) false
    else if !t.described then .fail s!"{name} of {t.name}, which is not bound or not recorded"
    else if op == "fence" && (type? tname).isSome then .now none false
    else if (op == "sample" || op == "gather" || op == "sample_compare" || op == "gather_compare") && (type? tname).isSome then
      unknown poisonOf ty
    else if op.startsWith "get_" && (type? tname).isSome then query poisonOf t (op.drop 4).toString ty args
    else if op == "read" || op == "write" then access poisonOf t (op == "read") tname quals ty args isDepth
    else if let some aop := texAtomicOp? op then
      match modelledAtomic t aop tname quals args with
      | .error w => .fail w
      | .ok _ =>
        if aop == "store" || ty == .void then
          if t.back.isSome then .fail s!"{t.name}: aliased buffer texture atomic write"
          else .now none false
        else if aop != "load" && t.back.isSome then
          .fail s!"{t.name}: aliased buffer texture atomic RMW"
        else unknown poisonOf ty
    else .fail s!"texture call {name}"

/-- The replay's answer to event `e`, if it involves a texture or sampler handle. -/
def answer (e : ThreadEvent) : Option Answer :=
  match e with
  | .call name ty args _ =>
    if args.any fun a => (handle? texs a).isSome then some (call texs poisonOf name ty args) else none
  | _ => none

end

/-- A modelled in-bounds texture access recorded by the witness replay (`Check/Replay.lean`)
for `race-texture` verification. -/
structure TexEvent where
  texIdx : Nat
  coord : Array Nat
  lod : Nat
  slice : Nat
  write : Bool
  thread : Nat
  line : Nat
  epoch : Nat
  val : Option ByteArray := none
  isAtomic : Bool := false
  deriving BEq

/-- `round(m * 2^e)`, ties to even (matching `Sem.Texture.rne`). -/
private def rneTex (m : Nat) (e : Int) : Nat :=
  if e ≥ 0 then m * 2 ^ e.toNat else
  let d := 2 ^ (-e).toNat
  let q := m / d
  let r := m % d
  if 2 * r > d || (2 * r == d && q % 2 == 1) then q + 1 else q

private def f16rtzTex (a : UInt64) : UInt64 :=
  if Sem.Float.isNaN .float a then 0x7E00
  else
    let b := Sem.Float.cvtR .float .half (Sem.Float.roundE .half) a
    if Sem.Float.cvtR .half .float (Sem.Float.roundE .float) b &&& 0x7FFFFFFF > a &&& 0x7FFFFFFF then b - 1
    else b

/-- Encode a single channel value for any modelled pixel format (matching `Sem.Texture.store`).
Returns `none` for sRGB formats (whose nonlinear transfer function is not modelled). -/
def encodeChannelFull (f : Format) (s : Shader) (v : Val) : Option Nat :=
  if f.srgb then none else
  let mask := 2 ^ f.bits - 1
  match f.kind with
  | .unorm | .snorm =>
    match v with
    | .flt k b =>
      let top : Nat := if f.kind == Chan.unorm then mask else 2 ^ (f.bits - 1) - 1
      let ng := Sem.Float.neg k b && !Sem.Float.isZero k b
      if Sem.Float.isNaN k b then some 0
      else if ng && f.kind == Chan.unorm then some 0
      else if b &&& Sem.Float.absMask k ≥ Sem.Float.one k then
        some (if ng then 2 ^ f.bits - top else top)
      else
        let c := rneTex ((Sem.Float.mant k b).toNat * top) (Sem.Float.expo k b)
        some (if ng && c != 0 then 2 ^ f.bits - c else c)
    | _ => none
  | .float =>
    match v with
    | .flt k b =>
      if f.bits == 16 then
        if s == .half then (if k == .half && !Sem.Float.isNaN k b then some b.toNat else none)
        else if k == .float then some (f16rtzTex b).toNat else none
      else if s == .half then
        if k != .half then none
        else if Sem.Float.isNaN k b then some 0x7FC00000
        else some (Sem.Float.cvtR .half .float (Sem.Float.roundE .float) b).toNat
      else if k == .float && !Sem.Float.isNaN k b then some b.toNat else none
    | _ => none
  | .uint =>
    match v with
    | .int 32 x => some (min x.toNat mask)
    | _ => none
  | .sint =>
    match v with
    | .int 32 x =>
      if f.bits == 32 then some x.toNat else
      let sv : Int := if x ≥ 0x80000000 then (x.toNat : Int) - 2 ^ 32 else x.toNat
      let h : Int := 2 ^ (f.bits - 1)
      let clamped : Int := max (-h) (min (h - 1) sv)
      some (Int.toNat (clamped % (2 ^ f.bits : Int)))
    | _ => none

/-- Encode `<4 x T>` texel lanes into `f.bpp` little-endian bytes for any modelled pixel format. -/
def encodeLanesFull (f : Format) (s : Shader) : Val → Option ByteArray
  | .vec vals => do
    let w := f.bits / 8
    if vals.size < f.n then none
    let ordered := if f.bgra && f.kind == .unorm && vals.size ≥ 4 then
      #[vals[2]!, vals[1]!, vals[0]!, vals[3]!]
    else vals.extract 0 f.n
    let cs ← ordered.mapM (encodeChannelFull f s)
    pure ⟨cs.foldl (fun bs c => bs ++ (Array.range w).map fun i => (c >>> (8 * i)).toUInt8) #[]⟩
  | _ => none

/-- Extract the concrete in-bounds texture access metadata from event `e` for `race-texture`
replay: `none` when `e` is not a texture read/write/sample/atomic (or is provably out of range);
`some none` when a texture access has an unknown coordinate/lod/slice/offset, an unencodable write
value (NaN/poison/undef/sRGB), or is a sample/gather (preventing false refutation);
`some (some (texIdx, coord, lod, slice, write, encodedVal?, isAtomic))` for a concrete in-bounds
non-atomic read/encoded write or atomic load/store/RMW. -/
def event? (texs : Array Tex) (e : ThreadEvent) :
    Option (Option (Nat × Array Nat × Nat × Nat × Bool × Option ByteArray × Bool)) :=
  match e with
  | .call name _ args _ =>
    if !args.any (fun a => (handle? texs a).isSome) then none else
    let parts := name.splitOn "."
    let head := parts.getD 1 ""
    let quals := parts.drop 2
    let (op, tname, isDepth) := splitTexName head
    if parts.head? != some "air" then some none else
    match args[0]?.bind (handle? texs) with
    | none => some none
    | some t =>
      if t.sampler || !t.described then some none
      else if (op == "fence" || op == "is_null" || op.startsWith "get_") && (type? tname).isSome then none
      else if (op == "sample" || op == "gather" || op == "sample_compare" || op == "gather_compare") &&
          (type? tname).isSome then some none
      else if op == "read" || op == "write" then
        let isRead := op == "read"
        match modelled t isRead tname quals args isDepth with
        | .error _ => some none
        | .ok (f, s, pos) =>
          let arg (k : String) : Option Val := (pos.lookup k).bind (args[·]?)
          let off? : Option (Option (Array Int)) := match arg "offset" with
            | none => some none
            | some ov => (signedLanesOf ov).map some
          let sl? : Option Nat := match arg "slice" with
            | none => some 0
            | some v => intVal v
          let lod? : Option Nat := match arg "lod" with
            | none => some 0
            | some v => intVal v
          match (arg "coord").bind lanesOf, off?, sl?, lod? with
          | some rawCoord, some off, some sl, some lod =>
            match applyOffset rawCoord off with
            | none => none
            | some coord =>
              let inb := lod < t.mips && sl < t.sliceCount &&
                (coord.toList.zip (List.range 3)).all fun (c, i) => c < t.extent lod i
              if !inb then none
              else if isRead then
                some (some (t.idx, coord, lod, sl, false, none, false))
              else
                match (arg "value").bind (encodeLanesFull f s) with
                | some bs => some (some (t.idx, coord, lod, sl, true, some bs, false))
                | none => some none
          | _, _, _, _ => some none
      else if let some aop := texAtomicOp? op then
        match modelledAtomic t aop tname quals args with
        | .error _ => some none
        | .ok (_, _, pos) =>
          let arg (k : String) : Option Val := (pos.lookup k).bind (args[·]?)
          let off? : Option (Option (Array Int)) := match arg "offset" with
            | none => some none
            | some ov => (signedLanesOf ov).map some
          let sl? : Option Nat := match arg "slice" with
            | none => some 0
            | some v => intVal v
          match (arg "coord").bind lanesOf, off?, sl? with
          | some rawCoord, some off, some sl =>
            match applyOffset rawCoord off with
            | none => none
            | some coord =>
              let inb := sl < t.sliceCount &&
                (coord.toList.zip (List.range 3)).all fun (c, i) => c < t.extent 0 i
              if !inb then none
              else if aop == "load" then
                some (some (t.idx, coord, 0, sl, false, none, true))
              else
                some (some (t.idx, coord, 0, sl, true, none, true))
          | _, _, _ => some none
      else some none
  | _ => none

/-- `air.get_read_sampler()` gives a null constant pointer (the interpreter's 0); every other call
is `o`'s. -/
def samplerOps {P : Type} (o : Ops P) : Ops P :=
  { o with call := fun ctx name rty args m =>
      if name == "air.get_read_sampler" then pure (some (.ptr 2 Ptr.null), m)
      else o.call ctx name rty args m }

/-! ## What the answers mean -/

/-- **An exact texel is the launch's.** A texel read is known only when the bytes the load
returned are the `n` bytes the backing span held at the launch's start, all initialised (the
scheduler answers bytes not all initialised with their states appended). -/
theorem texel_known {exact : ByteArray → Option Val} {snap : ByteArray} {n : Nat}
    {bs : ByteArray} {v : Val} (h : texel exact snap n bs = some v) :
    bs.size = n ∧ bs.data = snap.data ∧ exact bs = some v := by
  unfold texel at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    exact ⟨hc.1, hc.2, h⟩
  · cases h

/-- **Events without a handle are the replay's as before.** -/
theorem answer_none (texs : Array Tex) (poisonOf : Ty → Option Val) (e : ThreadEvent)
    (h : ∀ name ty args line, e = .call name ty args line → ∀ a ∈ args, handle? texs a = none) :
    answer texs poisonOf e = none := by
  unfold answer
  split
  · rename_i name ty args line
    have hn : (args.any fun a => (handle? texs a).isSome) = false := by
      rw [Array.any_eq_false]
      intro i hi
      simp [h name ty args line rfl args[i] (Array.getElem_mem hi)]
    simp [hn]
  · rfl

/-- **A write is never seen when it answers immediately.** An immediate write answer carries no
result and no unknown value. -/
theorem access_write (poisonOf : Ty → Option Val) (t : Tex) (tname : String) (quals : List String)
    (ty : Ty) (args : Array Val) (v : Option Val) (u : Bool)
    (h : access poisonOf t false tname quals ty args = .now v u) : v = none ∧ u = false := by
  unfold access at h
  split at h
  · cases h
  · simp only [Bool.not_false, ↓reduceIte] at h
    split at h
    · cases h; exact ⟨rfl, rfl⟩
    · split at h
      · split at h
        · cases h
        · split at h
          · split at h <;> cases h
          · cases h; exact ⟨rfl, rfl⟩
      · cases h

/-- **The exact lanes of an unsigned texel are its channels.** -/
theorem exactLanes_uint (f : Format) (raw : ByteArray) (hk : f.kind = .uint) (i : Nat) (hi : i < f.n) :
    ((exactLanes f .uint raw).map (·[i]?)) = some (some (.int 32 (UInt64.ofNat (leAt raw (i * (f.bits / 8)) (f.bits / 8))))) := by
  simp [exactLanes, hk, hi, Array.getElem?_append_left]

end AIRLean.Check.Texture
