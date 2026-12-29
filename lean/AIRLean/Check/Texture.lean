import AIRLean.Rec.Cert
import AIRLean.Sem.GroupEval

/-!
# Textures in the witness replay (`AIRLean.Check.Texture`)

Models Metal texture/sampler handles, exact dimension queries, read-only and writable
buffer-backed 2D texture accesses, `race-texture` event extraction (`event?`), and
`air.get_read_sampler()` (`samplerOps`).
-/

namespace AIRLean.Check.Texture
open Lean AIRLean.IR AIRLean.Sem AIRLean.Rec AIRLean.Rec.Cert

inductive Chan where | unorm | snorm | uint | sint | float
  deriving BEq, Repr

structure Format where
  n : Nat
  kind : Chan
  bits : Nat
  bgra : Bool := false
  srgb : Bool := false
  deriving BEq, Repr

private def stdFmtBases : List (Nat × Nat × Nat × Nat) :=
  [(1, 0, 20, 53), (2, 20, 60, 103), (4, 60, 110, 123)]

private def fmtSpecs (b8 b16 b32 : Nat) : List (Nat × Chan × Nat) :=
  [(10 + b8, .unorm, 8), (12 + b8, .snorm, 8), (13 + b8, .uint, 8), (14 + b8, .sint, 8),
   (b16, .unorm, 16), (b16 + 2, .snorm, 16), (b16 + 3, .uint, 16), (b16 + 4, .sint, 16), (b16 + 5, .float, 16),
   (b32, .uint, 32), (b32 + 1, .sint, 32), (b32 + 2, .float, 32)]

/-- The `MTLPixelFormat`s the interpreter models (`texture.FORMATS` + macOS BGRA/sRGB/depth). -/
def format? (f : Nat) : Option Format :=
  match f with
  | 11 => some ⟨1, .unorm, 8, false, true⟩
  | 31 => some ⟨2, .unorm, 8, false, true⟩
  | 71 => some ⟨4, .unorm, 8, false, true⟩
  | 80 => some ⟨4, .unorm, 8, true, false⟩
  | 81 => some ⟨4, .unorm, 8, true, true⟩
  | 250 => some ⟨1, .unorm, 16, false, false⟩
  | 252 => some ⟨1, .float, 32, false, false⟩
  | _ => stdFmtBases.findSome? fun (n, b8, b16, b32) =>
      (fmtSpecs b8 b16 b32).findSome? fun (code, k, bits) =>
        if f == code then some ⟨n, k, bits, false, false⟩ else none

def Format.bpp (f : Format) : Nat := f.n * (f.bits / 8)

def type? : String → Option (Nat × Nat × Bool)
  | "1d" => some (0, 1, false) | "1d_array" => some (1, 1, true) | "2d" => some (2, 2, false)
  | "2d_array" => some (3, 2, true) | "2d_ms" => some (4, 2, false)
  | "cube" => some (5, 2, true) | "cube_array" => some (6, 2, true)
  | "3d" => some (7, 3, false) | "2d_ms_array" => some (8, 2, true) | "buffer_1d" => some (9, 1, false)
  | _ => none

def splitTexName (head : String) : String × String × Bool :=
  match head.splitOn "_texture_" with
  | [o, t] => (o, t, false)
  | _ => match head.splitOn "_depth_" with
    | [o, t] => (o, t, true)
    | _ => (head, "", false)

inductive Shader where | float | half | uint | int
  deriving BEq, Repr

def shader? (sign last : String) : Option Shader :=
  match sign, last with
  | "", "v4f32" | "", "f32" => some .float
  | "", "v4f16" | "", "f16" => some .half
  | "u", "v4i32" => some .uint | "s", "v4i32" => some .int
  | _, _ => none

def compatible (k : Chan) (s : Shader) : Bool :=
  match k with
  | .unorm | .snorm | .float => s == .float || s == .half
  | .uint => s == .uint
  | .sint => s == .int

/-! ## The launch's textures -/

structure Tex where
  alloc : Nat
  idx : Nat := 0
  name : String
  sampler : Bool := false
  bound : Bool := false
  described : Bool := false
  type : Nat := 0
  fmt : Nat := 0
  size : Array Nat := #[0, 0, 0]
  mips : Nat := 1
  slices : Nat := 1
  samples : Nat := 1
  back : Option (Group.Loc × Nat × ByteArray) := none
  writable : Bool := false
  deriving Inhabited

def Tex.extent (t : Tex) (lod k : Nat) : Nat := max 1 (t.size.getD k 0 >>> lod)
def Tex.sliceCount (t : Tex) : Nat := if t.type == 5 || t.type == 6 then 6 * t.slices else t.slices

def make (line : Json) (args : Array (KernelArg × Nat))
    (views : Array (String × Nat × AddrSpace × Int × Nat)) (reached fixed : String → Bool) :
    Except String (Array Tex) :=
  let entries := match get? line "textures" with | some (.arr a) => a | _ => #[]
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
    let (w, h) := (t.size[0]!, t.size[1]!)
    let backed : Option Tex :=
      match format? t.fmt, (get? e "bytes_per_row").bind natOf, (get? e "buffer_offset").bind natOf with
      | some f, some bpr, some off =>
        let plainFmt := !isWritable || f.kind == .uint || f.kind == .sint ||
          (f.kind == .float && (f.bits == 16 || f.bits == 32))
        if type != 2 || t.mips != 1 || h == 0 || bpr == 0 || fixed bid || !plainFmt ||
            (get? e "swizzle").isSome || n "base_level" 0 != 0 || n "base_slice" 0 != 0 then none
        else
          let span := (h - 1) * bpr + w * f.bpp
          (views.find? fun (b, _, _, base, size) => b == bid && 0 ≤ base + off && base + off + span ≤ size).map
            fun (_, a, sp, base, _) => { t with writable := isWritable, back := some (⟨sp, a, (base + off).toNat⟩, bpr, .empty) }
      | _, _, _ => none
    match backed with
    | some tb => return tb
    | none =>
      if isWritable && reached bid then
        throw s!"{name}: a writable texture made from buffer {bid}, whose bytes its writes change"
      return t

def snapshot {M : Type} (mem : Group.Mem M) (m : M) (t : Tex) : Tex :=
  if t.writable then t else
  match t.back, format? t.fmt with
  | some (l, bpr, _), some f =>
    let span := (t.size[1]! - 1) * bpr + t.size[0]! * f.bpp
    match mem.load m l span with
    | .ok bs => { t with back := if bs.size == span then some (l, bpr, bs) else none }
    | .error _ => { t with back := none }
  | _, _ => { t with back := none }

/-! ## The answers -/

inductive Answer where
  | now (v : Option Val) (unknown : Bool)
  | load (l : Group.Loc) (n : Nat) (u : Val) (k : ByteArray → Option Val)
  | store (l : Group.Loc) (bs : ByteArray)
  | fail (why : String)

def leAt (bs : ByteArray) (o n : Nat) : Nat :=
  (List.range n).foldr (fun i acc => acc * 256 + (bs.get! (o + i)).toNat) 0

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
      .int 32 (UInt64.ofNat (if c ≥ 2 ^ (f.bits - 1) then c + 2 ^ 32 - 2 ^ f.bits else c))))
  | .float, .float =>
    if f.bits == 32 then some (pad (.flt .float 0) (.flt .float 0x3F800000) (lanes fun i => .flt .float (UInt64.ofNat (ch i)))) else none
  | .float, .half =>
    if f.bits == 16 then some (pad (.flt .half 0) (.flt .half 0x3C00) (lanes fun i => .flt .half (UInt64.ofNat (ch i)))) else none
  | _, _ => none

def readVal (ty : Ty) (lanes : Array Val) : Option Val :=
  match ty with
  | .struct [.vec 4 _, .int 8] _ => some (.agg #[.vec lanes, .int 8 0])
  | .struct [.float _, .int 8] _ => lanes[0]?.map fun v => .agg #[v, .int 8 0]
  | _ => none

def texel (exact : ByteArray → Option Val) (snap : ByteArray) (n : Nat) (bs : ByteArray) : Option Val :=
  if bs.size == n && bs.data == snap.data then exact bs else none

def intVal : Val → Option Nat | .int _ b => some b.toNat | _ => none
def lanesOf : Val → Option (Array Nat) | .vec es => es.mapM intVal | v => (intVal v).map (#[·])

def signedIntVal : Val → Option Int
  | .int w b =>
    let n := b.toNat
    some (if w > 0 && n ≥ 2 ^ (w - 1) then (n : Int) - (2 ^ w : Int) else (n : Int))
  | _ => none

def signedLanesOf : Val → Option (Array Int) | .vec es => es.mapM signedIntVal | v => (signedIntVal v).map (#[·])

def applyOffset (coord : Array Nat) (off? : Option (Array Int)) : Option (Array Nat) :=
  match off? with
  | none => some coord
  | some off => (Array.range coord.size).mapM fun i =>
      let c : Int := Int.ofNat (coord.getD i 0) + off.getD i 0
      if c < 0 then none else some c.toNat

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

private def layoutOf (init : List (String × Nat)) (start tail nargs : Nat)
    (fields : List (Bool × String)) : Option (List (String × Nat)) :=
  let (ps, i) := fields.foldl (fun (ps, i) (cond, nm) => if cond then (ps ++ [(nm, i)], i + 1) else (ps, i)) (init, start)
  if i + tail == nargs then some ps else none

def atomicArgLayout (aop tname : String) (arrayed : Bool) (nargs : Nat) : Option (List (String × Nat)) :=
  let hasOff := ["2d", "2d_array", "3d"].contains tname
  if aop == "store" then
    layoutOf [("value", 1), ("coord", 2)] 3 2 nargs [(arrayed, "slice"), (hasOff, "offset")]
  else
    layoutOf [("coord", 1)] 2 2 nargs [(arrayed, "slice"), (hasOff, "offset"), (aop != "load", "value")]

def argLayout (read : Bool) (tname : String) (arrayed : Bool) (nargs : Nat) (isDepth : Bool := false) :
    Option (List (String × Nat)) :=
  if isDepth && read then
    layoutOf [("coord", 3)] 4 1 nargs
      [(arrayed, "slice"), (["2d", "2d_array"].contains tname, "offset"), (!tname.startsWith "2d_ms", "lod")]
  else
    let i := if read then 2 else 1
    layoutOf [("coord", i)] (i + 1) 1 nargs
      [(arrayed, "slice"), (read && ["2d", "2d_array", "3d"].contains tname, "offset"),
       (!read, "value"), (tname != "buffer_1d" && !tname.startsWith "2d_ms", "lod")]

private def validateTexCall (t : Tex) (tname : String) (quals : List String) (nargs : Nat)
    (kindLabel compatLabel : String) (mkLayout : Bool → Option (List (String × Nat)))
    (extraOk : Shader → Bool) : Except String (Format × Shader × List (String × Nat)) := do
  let some (mtype, _, arrayed) := type? tname | throw s!"a texture of type {tname}"
  let some f := format? t.fmt | throw s!"{t.name}: pixel format {t.fmt}, which the interpreter does not model"
  let sign := match quals.reverse with
    | _ :: s :: _ => if s == "u" || s == "s" then s else ""
    | _ => ""
  let some s := shader? sign (quals.getLast?.getD "") | throw s!"{kindLabel} as {quals}"
  let some pos := mkLayout arrayed | throw s!"{kindLabel} of {nargs} operands"
  if t.type != mtype || !compatible f.kind s || !extraOk s then
    throw s!"{compatLabel} of {t.name} as {tname} {quals}, which the interpreter does not model"
  pure (f, s, pos)

def modelledAtomic (t : Tex) (aop tname : String) (quals : List String) (args : Array Val) :
    Except String (Format × Shader × List (String × Nat)) :=
  validateTexCall t tname quals args.size "a texture atomic" "a texture atomic"
    (atomicArgLayout aop tname · args.size) (fun s => !(aop != "load" && aop != "store" && s != .uint && s != .int))

def modelled (t : Tex) (read : Bool) (tname : String) (quals : List String) (args : Array Val)
    (isDepth : Bool := false) : Except String (Format × Shader × List (String × Nat)) :=
  validateTexCall t tname quals args.size "a texture access" "an access"
    (argLayout read tname · args.size isDepth) (fun _ => true)

private def rneTex (m : Nat) (e : Int) : Nat :=
  if e ≥ 0 then m * 2 ^ e.toNat else
  let d := 2 ^ (-e).toNat; let q := m / d; let r := m % d
  if 2 * r > d || (2 * r == d && q % 2 == 1) then q + 1 else q

private def f16rtzTex (a : UInt64) : UInt64 :=
  if Sem.Float.isNaN .float a then 0x7E00 else
  let b := Sem.Float.cvtR .float .half (Sem.Float.roundE .half) a
  if Sem.Float.cvtR .half .float (Sem.Float.roundE .float) b &&& 0x7FFFFFFF > a &&& 0x7FFFFFFF then b - 1 else b

def encodeChannelFull (f : Format) (s : Shader) (v : Val) : Option Nat :=
  if f.srgb then none else
  let mask := 2 ^ f.bits - 1
  match f.kind, v with
  | .unorm, .flt k b | .snorm, .flt k b =>
    let top : Nat := if f.kind == .unorm then mask else 2 ^ (f.bits - 1) - 1
    let ng := Sem.Float.neg k b && !Sem.Float.isZero k b
    if Sem.Float.isNaN k b || (ng && f.kind == .unorm) then some 0
    else if b &&& Sem.Float.absMask k ≥ Sem.Float.one k then some (if ng then 2 ^ f.bits - top else top)
    else
      let c := rneTex ((Sem.Float.mant k b).toNat * top) (Sem.Float.expo k b)
      some (if ng && c != 0 then 2 ^ f.bits - c else c)
  | .float, .flt k b =>
    if f.bits == 16 then
      if s == .half then (if k == .half && !Sem.Float.isNaN k b then some b.toNat else none)
      else if k == .float then some (f16rtzTex b).toNat else none
    else if s == .half then
      if k != .half then none
      else if Sem.Float.isNaN k b then some 0x7FC00000
      else some (Sem.Float.cvtR .half .float (Sem.Float.roundE .float) b).toNat
    else if k == .float && !Sem.Float.isNaN k b then some b.toNat else none
  | .uint, .int 32 x => some (min x.toNat mask)
  | .sint, .int 32 x =>
    if f.bits == 32 then some x.toNat else
    let sv : Int := if x ≥ 0x80000000 then (x.toNat : Int) - 2 ^ 32 else x.toNat
    let h : Int := 2 ^ (f.bits - 1)
    some (Int.toNat ((max (-h) (min (h - 1) sv)) % (2 ^ f.bits : Int)))
  | _, _ => none

def encodeChannel (f : Format) (s : Shader) (v : Val) : Option Nat :=
  if (f.kind == .uint && s == .uint) || (f.kind == .sint && s == .int) ||
      (f.kind == .float && ((s == .float && f.bits == 32) || (s == .half && f.bits == 16))) then
    encodeChannelFull f s v
  else none

private def packTexel (f : Format) (enc : Val → Option Nat) (ordered : Array Val) : Option ByteArray := do
  let w := f.bits / 8
  let cs ← ordered.mapM enc
  pure ⟨cs.foldl (fun bs c => bs ++ (Array.range w).map fun i => (c >>> (8 * i)).toUInt8) #[]⟩

def encodeLanes (f : Format) (s : Shader) : Val → Option ByteArray
  | .vec vals => if vals.size < f.n then none else packTexel f (encodeChannel f s) (vals.extract 0 f.n)
  | _ => none

def encodeLanesFull (f : Format) (s : Shader) : Val → Option ByteArray
  | .vec vals =>
    if vals.size < f.n then none else
    let ordered := if f.bgra && f.kind == .unorm && vals.size ≥ 4 then
      #[vals[2]!, vals[1]!, vals[0]!, vals[3]!] else vals.extract 0 f.n
    packTexel f (encodeChannelFull f s) ordered
  | _ => none

private def isSampleOp (op : String) : Bool :=
  op == "sample" || op == "gather" || op == "sample_compare" || op == "gather_compare"

private def decodeTexCoords (pos : List (String × Nat)) (args : Array Val) (hasLod : Bool) :
    Option (Option (Array Nat × Nat × Nat)) :=
  let arg (k : String) : Option Val := (pos.lookup k).bind (args[·]?)
  let off? : Option (Option (Array Int)) := match arg "offset" with
    | none => some none | some ov => (signedLanesOf ov).map some
  let natArg (k : String) : Option Nat := match arg k with | none => some 0 | some v => intVal v
  match (arg "coord").bind lanesOf, off?, natArg "slice", (if hasLod then natArg "lod" else some 0) with
  | some rawCoord, some off, some sl, some lod =>
    match applyOffset rawCoord off with
    | none => none
    | some coord => some (some (coord, sl, lod))
  | _, _, _, _ => some none

section
variable (texs : Array Tex) (poisonOf : Ty → Option Val)

def handle? : Val → Option Tex
  | .ptr _ q => texs.find? (·.alloc == q.alloc)
  | _ => none

def unknown (ty : Ty) : Answer :=
  match poisonOf ty with
  | some u => .now (some u) true
  | none => .fail "a texture call's result of a type without poison"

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
    else match t.back, (arg "coord").bind lanesOf, (arg "lod").bind intVal, poisonOf ty with
    | some (l0, bpr, snap), some rawCoord, some lod, some u =>
      let off? : Option (Option (Array Int)) := match arg "offset" with
        | none => some none | some ov => (signedLanesOf ov).map some
      match off?.bind (applyOffset rawCoord) with
      | some #[x, y] =>
        if lod == 0 && x < t.size[0]! && y < t.size[1]! then
          let r := y * bpr + x * f.bpp
          .load (l0.add r) f.bpp u
            (texel (fun bs => (exactLanes f s bs).bind (readVal ty)) (snap.extract r (r + f.bpp)) f.bpp)
        else .now (some u) true
      | _ => .now (some u) true
    | _, _, _, _ => unknown poisonOf ty

def axis? : String → Option Nat
  | "width" => some 0 | "height" => some 1 | "depth" => some 2 | _ => none

def query (t : Tex) (what : String) (ty : Ty) (args : Array Val) : Answer :=
  match ty with
  | .int w =>
    let res (v : Nat) : Answer := .now (some (.int w (UInt64.ofNat v &&& mask w))) false
    let lod : Option Nat := match args[1]? with | some v => intVal v | none => some 0
    match what, axis? what, lod with
    | "num_mip_levels", _, _ => res t.mips
    | "array_size", _, _ => res t.slices
    | "num_samples", _, _ => res t.samples
    | _, some k, some l => if l < t.mips then res (t.extent l k) else unknown poisonOf ty
    | _, some _, none => unknown poisonOf ty
    | _, none, _ => .fail s!"texture query get_{what}"
  | _ => .fail s!"get_{what} of type {repr ty}"

private def parseTexCall (name : String) (args : Array Val) :
    Except String (Tex × String × String × List String × Bool) := do
  let parts := name.splitOn "."
  let (op, tname, isDepth) := splitTexName (parts.getD 1 "")
  if parts.head? != some "air" then throw s!"a call of {name} on a texture or sampler"
  let some t := args[0]?.bind (handle? texs) | throw s!"{name} of a texture the replay cannot identify"
  if t.sampler then throw s!"{name} of a sampler"
  pure (t, op, tname, parts.drop 2, isDepth)

def call (name : String) (ty : Ty) (args : Array Val) : Answer :=
  match parseTexCall texs name args with
  | .error w => .fail w
  | .ok (t, op, tname, quals, isDepth) =>
    if op == "is_null" && (type? tname).isSome then .now (some (.int 1 (if t.bound then 0 else 1))) false
    else if !t.described then .fail s!"{name} of {t.name}, which is not bound or not recorded"
    else if op == "fence" && (type? tname).isSome then .now none false
    else if isSampleOp op && (type? tname).isSome then unknown poisonOf ty
    else if op.startsWith "get_" && (type? tname).isSome then query poisonOf t (op.drop 4).toString ty args
    else if op == "read" || op == "write" then access poisonOf t (op == "read") tname quals ty args isDepth
    else if let some aop := texAtomicOp? op then
      match modelledAtomic t aop tname quals args with
      | .error w => .fail w
      | .ok _ =>
        if aop == "store" || ty == .void then
          if t.back.isSome then .fail s!"{t.name}: aliased buffer texture atomic write" else .now none false
        else if aop != "load" && t.back.isSome then .fail s!"{t.name}: aliased buffer texture atomic RMW"
        else unknown poisonOf ty
    else .fail s!"texture call {name}"

def answer (e : ThreadEvent) : Option Answer :=
  match e with
  | .call name ty args _ =>
    if args.any fun a => (handle? texs a).isSome then some (call texs poisonOf name ty args) else none
  | _ => none

end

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

/-- Extract concrete in-bounds texture access metadata for `race-texture` replay. -/
def event? (texs : Array Tex) (e : ThreadEvent) :
    Option (Option (Nat × Array Nat × Nat × Nat × Bool × Option ByteArray × Bool)) :=
  match e with
  | .call name _ args _ =>
    if !args.any (fun a => (handle? texs a).isSome) then none else
    match parseTexCall texs name args with
    | .error _ => some none
    | .ok (t, op, tname, quals, isDepth) =>
      if !t.described then some none
      else if (op == "fence" || op == "is_null" || op.startsWith "get_") && (type? tname).isSome then none
      else if isSampleOp op && (type? tname).isSome then some none
      else if op == "read" || op == "write" then
        let isRead := op == "read"
        match modelled t isRead tname quals args isDepth with
        | .error _ => some none
        | .ok (f, s, pos) =>
          match decodeTexCoords pos args true with
          | none => none
          | some none => some none
          | some (some (coord, sl, lod)) =>
            if !(lod < t.mips && sl < t.sliceCount &&
                (coord.toList.zip (List.range 3)).all fun (c, i) => c < t.extent lod i) then none
            else if isRead then some (some (t.idx, coord, lod, sl, false, none, false))
            else match ((pos.lookup "value").bind (args[·]?)).bind (encodeLanesFull f s) with
              | some bs => some (some (t.idx, coord, lod, sl, true, some bs, false))
              | none => some (some (t.idx, coord, lod, sl, true, none, false))
      else if let some aop := texAtomicOp? op then
        match modelledAtomic t aop tname quals args with
        | .error _ => some none
        | .ok (_, _, pos) =>
          match decodeTexCoords pos args false with
          | none => none
          | some none => some none
          | some (some (coord, sl, _)) =>
            if !(sl < t.sliceCount && (coord.toList.zip (List.range 3)).all fun (c, i) => c < t.extent 0 i) then none
            else some (some (t.idx, coord, 0, sl, aop != "load", none, true))
      else some none
  | _ => none

def samplerOps {P : Type} (o : Ops P) : Ops P :=
  { o with call := fun ctx name rty args m =>
      if name == "air.get_read_sampler" then pure (some (.ptr 2 Ptr.null), m) else o.call ctx name rty args m }

/-! ## What the answers mean -/

theorem texel_known {exact : ByteArray → Option Val} {snap : ByteArray} {n : Nat}
    {bs : ByteArray} {v : Val} (h : texel exact snap n bs = some v) :
    bs.size = n ∧ bs.data = snap.data ∧ exact bs = some v := by
  unfold texel at h; split at h
  · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; exact ⟨hc.1, hc.2, h⟩
  · cases h

theorem answer_none (texs : Array Tex) (poisonOf : Ty → Option Val) (e : ThreadEvent)
    (h : ∀ name ty args line, e = .call name ty args line → ∀ a ∈ args, handle? texs a = none) :
    answer texs poisonOf e = none := by
  unfold answer; split
  · rename_i name ty args line
    simp; intro i hi; exact h name ty args line rfl args[i] (Array.getElem_mem hi)
  · rfl

theorem access_write (poisonOf : Ty → Option Val) (t : Tex) (tname : String) (quals : List String)
    (ty : Ty) (args : Array Val) (v : Option Val) (u : Bool)
    (h : access poisonOf t false tname quals ty args = .now v u) : v = none ∧ u = false := by
  unfold access at h; split at h; · cases h
  simp only [Bool.not_false, ↓reduceIte] at h
  repeat' (first | contradiction | (split at h))
  all_goals (cases h; exact ⟨rfl, rfl⟩)

theorem exactLanes_uint (f : Format) (raw : ByteArray) (hk : f.kind = .uint) (i : Nat) (hi : i < f.n) :
    ((exactLanes f .uint raw).map (·[i]?)) = some (some (.int 32 (UInt64.ofNat (leAt raw (i * (f.bits / 8)) (f.bits / 8))))) := by
  simp [exactLanes, hk, hi, Array.getElem?_append_left]

end AIRLean.Check.Texture
