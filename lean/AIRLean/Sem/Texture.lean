import AIRLean.Check.Texture
import AIRLean.Sem.MonitorCore
import AIRLean.Sem.FloatSpec

/-!
# Textures in the stage B finder (`tests/sem_ref/texture.py`)

The interpreter's texture model, for `Sem.Finder` (docs/apple-gpu.md 8, docs/lean.md "Textures
in the finder"). The finder must decide a launch with textures as the interpreter does, so this
is its model, not the witness replay's (`Check/Texture.lean`, whose formats, types and operand
layouts it shares):

* **Handles.** A texture argument is a pointer to an allocation of no bytes of its own, so a
  texture call is a call event with a shared pointer (`Finder.call`). The case gives what the
  interpreter's setup made of the recorded entries (`leandiff._textures`: `texture.setup`,
  `_place`): `Tex`, with the buffer span a 2D texture is made from (`back`) and its bytes at the
  launch's start.
* **Calls** (`call`, `texture.make`'s closures): size queries, `is_null`, `fence`, `sample` and
  `gather` (zero, approximate), reads and writes with the interpreter's checks. What it does not
  model (an unidentified or unrecorded texture, a format, type or shader type outside its
  tables, a texel offset) stops the finder: the interpreter stops there too.
* **Conversions** (`decode`, `encode`) are the interpreter's, bit for bit: its binary64
  arithmetic through `FloatSpec`, then the formats' roundings. A NaN whose payload the
  interpreter's host floats would change stops the finder.
* **What a read sees.** A texel of a backed texture is exact when no texture write and no
  tainted region may have written it (`Dyn`), its bytes are exact (`MemSh.exactIn`) and they are
  the span's bytes at the start (`texel`); any other read is tainted. A backed read in range that
  is not exact sets `read_tainted`. The bytes come through the scheduler from address space
  `space + 4` (`GroupEval.stateLoc`), which the race detector does not record: the interpreter
  reads them directly. Exact bytes an exact store changed stop the finder.
* **What a write does.** In range, a backed texel's bytes, tainted for plain loads (the
  interpreter's `_write_leaf_state(..., 1)`), stored without a race record (`Ans.write`); the
  texel is written. A write on a tainted path or at a tainted coordinate taints the texture
  (`taintAll`: dirty, its span tainted), as does a tainted region with a texture write in its
  may-write set (`atBranch`, `Machine.taint_writes`).
* **Findings** (`TF`), in the interpreter's order: a poison-like coordinate (`report_bad`, SUSPECT
  with its note), a coordinate, mip level or slice out of range (SUSPECT `oob-read` /
  `oob-write`: MSL 2.2 defines them), a poison-like stored value.
-/

namespace AIRLean.Sem.Texture
open AIRLean.IR AIRLean.Sem AIRLean.Sem.Eval AIRLean.Sem.Shadow AIRLean.Sem.Monitor
open AIRLean.Check.Texture (Tex Format Chan Shader type? format? modelled modelledAtomic
  lanesOf signedLanesOf applyOffset intVal axis? leAt readVal splitTexName texAtomicOp?)

/-! ## Conversions (`texture.decode`, `encode`) -/

/-- `fp.r32` / `fp.r16` of a binary64 value (bits): round to nearest even. -/
def round (s : Shader) (d : UInt64) : Val :=
  match s with
  | .half => .flt .half (Float.cvtR .double .half (Float.roundE .half) d)
  | _ => .flt .float (Float.cvtR .double .float (Float.roundE .float) d)

/-- The binary64 quotient `a / b` of two integers (Python's `a / b`). -/
def quot (a : Int) (b : Nat) : UInt64 :=
  FloatSpec.div .double (FloatSpec.ofInt .double a) (FloatSpec.ofInt .double b)

/-- The register lane a read of channel value `c` gives for shader type `s`. -/
def channel (f : Format) (s : Shader) (c : Nat) : Val :=
  match f.kind with
  | .unorm => round s (quot c (2 ^ f.bits - 1))
  | .snorm =>
    -- `max(c / (2^(b-1) - 1), -1.0)`: only the most negative value is below -1
    let h := 2 ^ (f.bits - 1)
    if c == h then round s 0xBFF0000000000000
    else round s (quot (if c > h then (c : Int) - 2 ^ f.bits else c) (h - 1))
  | .float =>
    if f.bits == 16 then
      if s == .half then .flt .half c.toUInt64
      else .flt .float (Float.cvtR .half .float (Float.roundE .float) c.toUInt64)
    else if s == .half then .flt .half (Float.cvtR .float .half (Float.roundE .half) c.toUInt64)
    else .flt .float c.toUInt64
  | .sint => .int 32 (if c ≥ 2 ^ (f.bits - 1) then (c + 2 ^ 32 - 2 ^ f.bits).toUInt64 else c.toUInt64)
  | .uint => .int 32 c.toUInt64

/-- The 4 register lanes a read of the texel bytes `raw` gives: missing channels read 0, alpha
1. Swaps R and B channels for BGRA unorm formats. -/
def decode (f : Format) (s : Shader) (raw : ByteArray) : Array Val :=
  let w := f.bits / 8
  let (z, one) : Val × Val := match s with
    | .float => (.flt .float 0, .flt .float 0x3F800000)
    | .half => (.flt .half 0, .flt .half 0x3C00)
    | _ => (.int 32 0, .int 32 1)
  (Array.range 4).map fun i =>
    let ci := match f.bgra, f.kind with
      | true, .unorm => if i == 0 then 2 else if i == 2 then 0 else i
      | _, _ => i
    if i < f.n then channel f s (leAt raw (ci * w) w) else if i == 3 then one else z

/-- A NaN lane: the interpreter holds it as a host float, whose payload the finder does not
follow. -/
def nanLane : Val → Bool
  | .flt k b => Float.isNaN k b
  | _ => false

/-- float32 bits to half bits as a texture write rounds them (`texture._f16_rtz`): toward zero,
finite overflow to the largest half, NaN to `0x7e00`. -/
def f16rtz (a : UInt64) : UInt64 :=
  let sgn : UInt64 := if a &&& 0x80000000 != 0 then 0x8000 else 0
  if Float.isNaN .float a then 0x7E00
  else if Float.isInf .float a then sgn ||| 0x7C00
  else if a &&& 0x7FFFFFFF ≥ 0x477FE000 then sgn ||| 0x7BFF
  else
    let b := Float.cvtR .float .half (Float.roundE .half) a
    if Float.cvtR .half .float (Float.roundE .float) b &&& 0x7FFFFFFF > a &&& 0x7FFFFFFF then b - 1
    else b

/-- `round(m * 2^e)`, ties to even (Python `round` of an exact binary64 value). -/
def rne (m : Nat) (e : Int) : Nat :=
  if e ≥ 0 then m * 2 ^ e.toNat else
  let d := 2 ^ (-e).toNat
  let q := m / d
  let r := m % d
  if 2 * r > d || (2 * r == d && q % 2 == 1) then q + 1 else q

/-- The channel value a write of register lane `v` (shader type `s`) stores, or none for a lane
of another kind, an sRGB format (nonlinear transfer function not modelled), or a NaN whose bits
the interpreter's host float would not keep. -/
def store (f : Format) (s : Shader) (v : Val) : Option Nat := do
  let mask := 2 ^ f.bits - 1
  match f.kind with
  | .unorm | .snorm =>
    if f.srgb then none
    let .flt k b := v | none
    -- NaN → 0, clamped to [0 or -1, 1], then `round(x * top)` (exact), ties to even
    let top : Nat := if f.kind == .unorm then mask else 2 ^ (f.bits - 1) - 1
    let ng := Float.neg k b && !Float.isZero k b
    if Float.isNaN k b then pure 0
    else if ng && f.kind == .unorm then pure 0
    else if b &&& Float.absMask k ≥ Float.one k then
      pure (if ng then 2 ^ f.bits - top else top)
    else
      let c := rne ((Float.mant k b).toNat * top) (Float.expo k b)
      pure (if ng && c != 0 then 2 ^ f.bits - c else c)
  | .float =>
    let .flt k b := v | none
    if f.bits == 16 then
      if s == .half then (if k == .half && !Float.isNaN k b then some b.toNat else none)
      else if k == .float then some (f16rtz b).toNat else none
    else if s == .half then
      if k != .half then none
      else if Float.isNaN k b then some 0x7FC00000
      else some (Float.cvtR .half .float (Float.roundE .float) b).toNat
    else if k == .float && !Float.isNaN k b then some b.toNat else none
  | .uint =>
    let .int 32 x := v | none
    pure (min x.toNat mask)
  | .sint =>
    let .int 32 x := v | none
    if f.bits == 32 then pure x.toNat else
    let sv : Int := if x ≥ 0x80000000 then (x.toNat : Int) - 2 ^ 32 else x.toNat
    let h : Int := 2 ^ (f.bits - 1)
    pure ((max (-h) (min (h - 1) sv)) % (2 ^ f.bits : Int)).toNat

/-- The texel bytes a write of register lanes `vals` stores (`texture.encode`), or none for an
sRGB format (nonlinear transfer function not modelled). -/
def encode (f : Format) (s : Shader) (vals : Array Val) : Option ByteArray := do
  if f.srgb then none
  let w := f.bits / 8
  if vals.size < f.n then none
  let ordered := if f.bgra && f.kind == .unorm && vals.size ≥ 4 then
    #[vals[2]!, vals[1]!, vals[0]!, vals[3]!]
  else vals.extract 0 f.n
  let cs ← ordered.mapM (store f s)
  pure ⟨cs.foldl (fun bs c => bs ++ (Array.range w).map fun i => (c >>> (8 * i)).toUInt8) #[]⟩

/-! ## The textures' state -/

/-- A texel identity: `(texIdx, x, y, z, slice, lod)`. -/
abbrev TexKey := Nat × Nat × Nat × Nat × Nat × Nat

/-- One thread's in-epoch texture access: thread index, AIR line, `(tg, lid)`, whether path and
coordinates were untainted (`exact`), encoded texel bytes for exact writes (`val`), and whether
the access is an atomic texture operation (`isAtomic`). -/
structure TexAcc where
  tid : Nat
  line : Nat
  tg : Dim3
  lid : Dim3
  exact : Bool := true
  val : Option ByteArray := none
  isAtomic : Bool := false
  deriving Inhabited

private def sameOptBytes : Option ByteArray → Option ByteArray → Bool
  | none, none => true
  | some a, some b => a.data == b.data
  | _, _ => false

private def sameTexAcc (a b : TexAcc) : Bool :=
  a.tid == b.tid && a.line == b.line && a.exact == b.exact &&
  a.isAtomic == b.isAtomic && sameOptBytes a.val b.val

private def pushAcc {κ : Type} [BEq κ] [Hashable κ]
    (m : Std.HashMap κ (Array TexAcc)) (k : κ) (acc : TexAcc) :
    Std.HashMap κ (Array TexAcc) :=
  let arr := m.getD k #[]
  if arr.any (sameTexAcc · acc) then m
  else m.insert k (arr.push acc)

/-- What the launch's texture calls changed, by position in the launch's textures
(`Texture.written`, `dirty`) plus per-epoch texel race tracking (`reads`, `writes`). -/
structure Dyn where
  /-- Texels written across the launch: texture, x, y, z, slice, mip level. -/
  written : Std.HashSet TexKey := {}
  dirty : Std.HashSet Nat := {}
  /-- In-epoch texel reads and writes (cleared on `threadgroup_barrier(mem_flags::mem_texture)`). -/
  reads : Std.HashMap TexKey (Array TexAcc) := {}
  writes : Std.HashMap TexKey (Array TexAcc) := {}
  /-- In-epoch whole-texture `sample`/`gather` reads (keyed by texture index). -/
  samples : Std.HashMap Nat (Array TexAcc) := {}
  deriving Inhabited

/-- Clear per-epoch texel race history after a `mem_texture` barrier. -/
def Dyn.clearRaces (d : Dyn) : Dyn := { d with reads := {}, writes := {}, samples := {} }

/-- The launch's texture a handle value names (`texture.of_handle`). -/
def handle? (txs : Array Tex) (v : Val) : Option Nat :=
  match v with
  | .ptr _ q => if q.off == 0 then txs.findIdx? (·.alloc == q.alloc) else none
  | _ => none

/-- Does a call operand name one of the launch's textures? -/
def isHandle (txs : Array Tex) (v : Val) : Bool := (handle? txs v).isSome

/-- `Texture.taint_all`: the texture is dirty, its backing span tainted (`_taint_bytes`, in any
address space). -/
def taintAll (txs : Array Tex) (k : Nat) (dyn : Dyn) (ms : MemShs) : Dyn × MemShs :=
  let dyn := { dyn with dirty := dyn.dirty.insert k }
  match (txs[k]?).bind (·.back) with
  | some (l, _, snap) => (dyn, ms.modify l.alloc fun (s, as) => (s.taint l.off snap.size, as))
  | none => (dyn, ms)

/-! ## Calls (`texture.make`) -/

/-- A finding of a texture call. -/
inductive TF where
  /-- `report_bad` of the poison-like value with shadow `s` used as `use` (`u` gives its tier;
  `note`: SUSPECT, with that text). -/
  | bad (s : Sh) (use : String) (u : Rules.Use) (note : String)
  /-- `_report_oob`: a write or read out of range (SUSPECT) of the texture at position `k`, at
  coordinate, mip level and slice. -/
  | oob (write : Bool) (k : Nat) (coord : Array Nat) (lod slice : Nat)
  /-- Unsynchronized concurrent texture access across threads in the same threadgroup epoch
  without `threadgroup_barrier(mem_flags::mem_texture)` (`exact = true` for untainted exact-texel
  read/write or differing-value write/write races). -/
  | race (write otherWrite : Bool) (k : Nat) (coord : Array Nat) (lod slice : Nat)
      (otherTg otherLid : Dim3) (otherLine : Nat) (exact : Bool)

/-- How a call is answered. -/
inductive Ans where
  /-- At once: the result (none for `void`) and its shadow. -/
  | now (v : Option Val) (s : Shd)
  /-- After a load of the `n` texel bytes at `l`: `k` gives the result and its shadow, or why
  the finder stops. -/
  | texel (l : Group.Loc) (n : Nat) (k : ByteArray → Except String (Val × Shd))
  /-- After a store of the texel bytes `bs` at `l`, which the race detector does not record. -/
  | write (l : Group.Loc) (bs : ByteArray)
  /-- After an atomic read-modify-write of `n` bytes at `l`: reads current bytes quietly,
  computes `(newBytes, result?, resultShadow)`, and writes `newBytes` quietly. -/
  | rmw (l : Group.Loc) (n : Nat) (upd : ByteArray → Except String (ByteArray × Option Val × Shd))

structure Out where
  ans : Ans
  fnds : Array TF := #[]
  dyn : Dyn
  ms : MemShs
  /-- A backed read in range that is not exact (`Machine.read_tainted`). -/
  rt : Bool := false

private def firstBadAux (fuel : Nat) (s : Shd) : Option Sh :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    match s with
    | .one x => if x.bad.isSome then some x else none
    | .many xs => xs.findSome? (firstBadAux fuel)

/-- The first poison-like value of a shadow (`first_bad`). -/
def firstBad (s : Shd) : Option Sh := firstBadAux 10000 s

private def taintedAux (fuel : Nat) (s : Shd) : Bool :=
  match fuel with
  | 0 => true
  | fuel + 1 =>
    match s with
    | .one x => !x.isExact || x.bad.any (·.taint)
    | .many xs => xs.any (taintedAux fuel)

/-- Does a shadow make a value tainted (`is_tainted`)? -/
def tainted (s : Shd) : Bool := taintedAux 10000 s

/-- A read's result shadow, `(1 if sh or tainted else 0, 1)`. -/
def readSh (t : Bool) : Shd := .many #[.one (if t then { lvl := .gen } else {}), .one { lvl := .gen }]

/-- The result of a backed read in range from the bytes `bs` the load returned: exact when the
texel was exact before (`pre`), the access is not tainted and the bytes are the span's at the
start (`snap`). -/
def texel (f : Format) (s : Shader) (ty : Ty) (pre taint : Bool) (snap bs : ByteArray) :
    Except String (Val × Shd) := do
  let raw := bs.extract 0 f.bpp
  if pre && raw.data != snap.data then throw "a texel an exact store changed"
  let lanes := decode f s raw
  if lanes.any nanLane then throw "a texture read of a NaN"
  let some v := readVal ty lanes | throw s!"a texture read of type {repr ty}"
  pure (v, readSh (!pre || taint))

section
variable (txs : Array Tex) (dyn : Dyn) (ms : MemShs)

/-- A size query `what` of texture `t` (`texture._query`). -/
def query (t : Tex) (what : String) (ty : Ty) (args : Array Val) (shs : Array Shd) :
    Except String Out := do
  let axis := axis? what
  if axis.isNone && what != "num_mip_levels" && what != "array_size" && what != "num_samples" then
    throw s!"texture query get_{what}"
  let .int w := ty | throw s!"get_{what} of type {repr ty}"
  let some lod := (match args[1]? with
    | some v => intVal v
    | none => some 0) | throw s!"get_{what}'s mip level"
  let sh := !((shs[1]?).all Shd.clean)
  let (v, sh) := match what, axis with
    | "num_mip_levels", _ => (t.mips, sh)
    | "array_size", _ => (t.slices, sh)
    | "num_samples", _ => (t.samples, sh)
    | _, some k => if lod < t.mips then (t.extent lod k, sh) else (0, true)
    | _, none => (0, sh)
  pure { ans := .now (some (.int w (v.toUInt64 &&& mask w)))
           (if sh then .one { lvl := .gen } else .exact), dyn, ms }

/-- A read or write of the texture at position `k` (`texture.make`'s closure), on a tainted path
when `pt`, from thread `(tid, tg, lid)` at `line`. -/
def access (k : Nat) (t : Tex) (read : Bool) (tname : String) (quals : List String) (ty : Ty)
    (args : Array Val) (shs : Array Shd) (pt : Bool) (isDepth : Bool := false)
    (tid : Nat := 0) (tg lid : Dim3 := default) (line : Nat := 0) : Except String Out := do
  let op := if read then "read" else "write"
  let (f, s, pos) ← modelled t read tname quals args isDepth
  let arg (n : String) : Option Val := (pos.lookup n).bind (args[·]?)
  let sh (n : String) : Option Shd := (pos.lookup n).bind (shs[·]?)
  let int (n : String) : Except String Nat := match arg n with
    | none => pure 0
    | some v => match intVal v with
      | some x => pure x
      | none => throw s!"a texture {op}'s {n}"
  let some rawCoord := (arg "coord").bind lanesOf | throw s!"a texture {op}'s coordinate"
  let off? : Option (Array Int) ← match arg "offset" with
    | none => pure none
    | some ov => match signedLanesOf ov with
      | some o => pure (some o)
      | none => throw s!"a texture {op}'s offset"
  let sl ← int "slice"
  let lod ← int "lod"
  let cs := ["coord", "slice", "lod", "offset"].filterMap sh
  let mut fnds : Array TF := #[]
  if let some b := cs.findSome? firstBad then
    fnds := fnds.push (.bad b s!"texture coordinate of a {op} of {t.name}" .address
      "; SUSPECT: MSL defines out-of-range texture accesses")
  let taint := pt || cs.any tainted
  let (coord, negOff) := match applyOffset rawCoord off? with
    | some c => (c, false)
    | none => (rawCoord, true)
  let inb := !negOff && lod < t.mips && sl < t.sliceCount &&
    (coord.toList.zip (List.range 3)).all fun (c, i) => c < t.extent lod i
  if !inb then fnds := fnds.push (.oob (!read) k coord lod sl)
  let key : TexKey := (k, coord.getD 0 0, coord.getD 1 0, coord.getD 2 0, sl, lod)
  let at0 (l0 : Group.Loc) (bpr : Nat) : Nat × Group.Loc :=
    let r := coord.getD 1 0 * bpr + coord.getD 0 0 * f.bpp
    (r, l0.add r)
  let mut dyn := dyn
  if read then
    if inb then
      for wa in dyn.writes.getD key #[] do
        if wa.tid != tid then
          fnds := fnds.push (.race false true k coord lod sl wa.tg wa.lid wa.line (!taint && wa.exact))
      dyn := { dyn with reads := pushAcc dyn.reads key { tid, line, tg, lid, exact := !taint } }
    match t.back, inb with
    | some (l0, bpr, snap), true =>
      let (r, l) := at0 l0 bpr
      let ex := (ms.get? l.alloc).any fun (m, _) => m.exactIn l.off f.bpp
      let pre := !dyn.dirty.contains k && !dyn.written.contains key && ex && !f.srgb
      pure { ans := .texel (GroupEval.stateLoc l) f.bpp
               (texel f s ty pre (taint || f.srgb) (snap.extract r (r + f.bpp))),
             fnds, dyn, ms, rt := !pre }
    | _, _ =>
      -- not backed, or out of range: zero, tainted
      let some u := readVal ty (decode f s (ByteArray.mk (Array.replicate f.bpp 0)))
        | throw s!"a texture read of type {repr ty}"
      pure { ans := .now (some u) (readSh true), fnds, dyn, ms }
  else
    let some (.vec vals) := arg "value" | throw "a texture write's value"
    let stored := match sh "value" with
      | some (.many xs) => some (Shd.many (xs.extract 0 f.n))
      | x => x
    if let some b := stored.bind firstBad then
      fnds := fnds.push (.bad b s!"value stored to {t.name}" .store "")
    if inb then
      let valExact := stored.all fun shv => !tainted shv && (firstBad shv).isNone
      let wBytes := if !taint && valExact then encode f s vals else none
      for wa in dyn.writes.getD key #[] do
        if wa.tid != tid then
          let diffVal := match wa.val, wBytes with
            | some a, some b => a.data != b.data
            | _, _ => false
          fnds := fnds.push (.race true true k coord lod sl wa.tg wa.lid wa.line (!taint && wa.exact && diffVal))
      for ra in dyn.reads.getD key #[] do
        if ra.tid != tid then
          fnds := fnds.push (.race true false k coord lod sl ra.tg ra.lid ra.line (!taint && ra.exact))
      if let some sa := (dyn.samples.getD k #[]).find? (fun sa => sa.tid != tid) then
        fnds := fnds.push (.race true false k coord lod sl sa.tg sa.lid sa.line false)
      dyn := { dyn with written := dyn.written.insert key,
                        writes := pushAcc dyn.writes key { tid, line, tg, lid, exact := !taint, val := wBytes } }
    match t.back, inb with
    | some (l0, bpr, _), true =>
      let some bs := encode f s vals | throw "a texture write's value"
      let l := (at0 l0 bpr).2
      -- the bytes are tainted for plain loads (no ordering), then `taint_all` when tainted
      let ms := ms.modify l.alloc fun (m, as) => (m.store l.off f.bpp { lvl := .gen }, as)
      let (dyn', ms) := if taint then taintAll txs k dyn ms else (dyn, ms)
      pure { ans := .write l bs, fnds, dyn := dyn', ms }
    | _, _ =>
      let (dyn', ms) := if taint then taintAll txs k dyn ms else (dyn, ms)
      pure { ans := .now none .exact, fnds, dyn := dyn', ms }

/-- Apply a 32-bit texture atomic integer RMW operation to one channel. -/
private def texRmwLane (aop : String) (signed : Bool) (o v : UInt64) : Option UInt64 :=
  let m := mask 32
  let sb : UInt64 := 0x80000000
  let sle (a b : UInt64) := (a ^^^ sb) ≤ (b ^^^ sb)
  match aop with
  | "xchg" => some (v &&& m)
  | "add" => some ((o + v) &&& m)
  | "sub" => some ((o - v) &&& m)
  | "and" => some ((o &&& v) &&& m)
  | "or" => some ((o ||| v) &&& m)
  | "xor" => some ((o ^^^ v) &&& m)
  | "min" => some ((if signed then (if sle o v then o else v) else (if o ≤ v then o else v)) &&& m)
  | "max" => some ((if signed then (if sle v o then o else v) else (if v ≤ o then o else v)) &&& m)
  | _ => none

/-- Format a texture atomic return value (`<4 x i32>` or `{ <4 x i32>, i8 }`). -/
private def atomicRetVal (ty : Ty) (lanes : Array Val) : Option Val :=
  match ty with
  | .vec 4 _ => some (.vec lanes)
  | _ => readVal ty lanes

/-- A texture atomic (`atomic_{load,store,exchange,fetch_*}_explicit_texture_*`). -/
def atomicAccess (k : Nat) (t : Tex) (aop tname : String) (quals : List String) (ty : Ty)
    (args : Array Val) (shs : Array Shd) (pt : Bool) (tid : Nat := 0) (tg lid : Dim3 := default)
    (line : Nat := 0) : Except String Out := do
  let (f, s, pos) ← modelledAtomic t aop tname quals args
  let arg (n : String) : Option Val := (pos.lookup n).bind (args[·]?)
  let sh (n : String) : Option Shd := (pos.lookup n).bind (shs[·]?)
  let some rawCoord := (arg "coord").bind lanesOf | throw s!"a texture atomic {aop}'s coordinate"
  let off? : Option (Array Int) ← match arg "offset" with
    | none => pure none
    | some ov => match signedLanesOf ov with
      | some o => pure (some o)
      | none => throw s!"a texture atomic {aop}'s offset"
  let sl ← match arg "slice" with
    | none => pure 0
    | some v => match intVal v with
      | some x => pure x
      | none => throw s!"a texture atomic {aop}'s slice"
  let cs := ["coord", "slice", "offset"].filterMap sh
  let isRead := aop == "load"
  let mut fnds : Array TF := #[]
  if let some b := cs.findSome? firstBad then
    fnds := fnds.push (.bad b s!"texture coordinate of an atomic {aop} of {t.name}" .address
      "; SUSPECT: MSL defines out-of-range texture accesses")
  let taint := pt || cs.any tainted
  let (coord, negOff) := match applyOffset rawCoord off? with
    | some c => (c, false)
    | none => (rawCoord, true)
  let inb := !negOff && sl < t.sliceCount &&
    (coord.toList.zip (List.range 3)).all fun (c, i) => c < t.extent 0 i
  if !inb then fnds := fnds.push (.oob (!isRead) k coord 0 sl)
  let key : TexKey := (k, coord.getD 0 0, coord.getD 1 0, coord.getD 2 0, sl, 0)
  let at0 (l0 : Group.Loc) (bpr : Nat) : Nat × Group.Loc :=
    let r := coord.getD 1 0 * bpr + coord.getD 0 0 * f.bpp
    (r, l0.add r)
  let mut dyn := dyn
  if isRead then
    if inb then
      for wa in dyn.writes.getD key #[] do
        if !wa.isAtomic && wa.tid != tid then
          fnds := fnds.push (.race false true k coord 0 sl wa.tg wa.lid wa.line (!taint && wa.exact))
      dyn := { dyn with reads := pushAcc dyn.reads key { tid, line, tg, lid, exact := !taint, isAtomic := true } }
    match t.back, inb with
    | some (l0, bpr, snap), true =>
      let (r, l) := at0 l0 bpr
      let ex := (ms.get? l.alloc).any fun (m, _) => m.exactIn l.off f.bpp
      let pre := !dyn.dirty.contains k && !dyn.written.contains key && ex && !f.srgb
      pure { ans := .texel (GroupEval.stateLoc l) f.bpp fun bs => do
               let raw := bs.extract 0 f.bpp
               if pre && raw.data != (snap.extract r (r + f.bpp)).data then throw "a texel an exact store changed"
               let lanes := decode f s raw
               let some v := atomicRetVal ty lanes | throw s!"a texture atomic load of type {repr ty}"
               pure (v, if !pre || taint then .one { lvl := .gen } else .exact),
             fnds, dyn, ms, rt := !pre }
    | _, _ =>
      let some u := atomicRetVal ty (decode f s (ByteArray.mk (Array.replicate f.bpp 0)))
        | throw s!"a texture atomic load of type {repr ty}"
      pure { ans := .now (some u) (.one { lvl := .gen }), fnds, dyn, ms }
  else
    let some (.vec vals) := arg "value" | throw s!"a texture atomic {aop}'s value"
    let stored := match sh "value" with
      | some (.many xs) => some (Shd.many (xs.extract 0 f.n))
      | x => x
    if let some b := stored.bind firstBad then
      fnds := fnds.push (.bad b s!"value stored to {t.name}" .store "")
    if inb then
      for wa in dyn.writes.getD key #[] do
        if !wa.isAtomic && wa.tid != tid then
          fnds := fnds.push (.race true true k coord 0 sl wa.tg wa.lid wa.line false)
      for ra in dyn.reads.getD key #[] do
        if !ra.isAtomic && ra.tid != tid then
          fnds := fnds.push (.race true false k coord 0 sl ra.tg ra.lid ra.line (!taint && ra.exact))
      if let some sa := (dyn.samples.getD k #[]).find? (fun sa => !sa.isAtomic && sa.tid != tid) then
        fnds := fnds.push (.race true false k coord 0 sl sa.tg sa.lid sa.line false)
      dyn := { dyn with written := dyn.written.insert key,
                        writes := pushAcc dyn.writes key { tid, line, tg, lid, exact := !taint, val := none, isAtomic := true } }
    if aop == "store" then
      match t.back, inb with
      | some (l0, bpr, _), true =>
        let some bs := encode f s vals | throw "a texture atomic store's value"
        let l := (at0 l0 bpr).2
        let ms := ms.modify l.alloc fun (m, as) => (m.store l.off f.bpp { lvl := .gen }, as)
        let (dyn', ms) := if taint then taintAll txs k dyn ms else (dyn, ms)
        pure { ans := .write l bs, fnds, dyn := dyn', ms }
      | _, _ =>
        let (dyn', ms) := if taint then taintAll txs k dyn ms else (dyn, ms)
        pure { ans := .now none .exact, fnds, dyn := dyn', ms }
    else
      let signed := s == .int
      match t.back, inb with
      | some (l0, bpr, _), true =>
        let l := (at0 l0 bpr).2
        let ms := ms.modify l.alloc fun (m, as) => (m.store l.off f.bpp { lvl := .gen }, as)
        let (dyn', ms) := if taint then taintAll txs k dyn ms else (dyn, ms)
        pure { ans := .rmw l f.bpp fun bs => do
                 let oldLanes := decode f s (bs.extract 0 f.bpp)
                 let newLanes ← (Array.range 4).mapM fun i =>
                   match (oldLanes[i]? : Option Val), (vals[i]? : Option Val) with
                   | some (.int 32 o), some (.int 32 v) =>
                     match texRmwLane aop signed o v with
                     | some nv => pure (.int 32 nv)
                     | none => throw s!"texture atomic {aop}"
                   | _, _ => throw s!"texture atomic {aop}"
                 let some newBs := encode f s newLanes | throw s!"texture atomic {aop} encode"
                 let ret? ← if ty == .void then pure none else
                   match atomicRetVal ty oldLanes with
                   | some v => pure (some v)
                   | none => throw s!"a texture atomic {aop} of type {repr ty}"
                 pure (newBs, ret?, .one { lvl := .gen }),
               fnds, dyn := dyn', ms }
      | _, _ =>
        let (dyn', ms) := if taint then taintAll txs k dyn ms else (dyn, ms)
        if ty == .void then
          pure { ans := .now none .exact, fnds, dyn := dyn', ms }
        else
          let some u := atomicRetVal ty (decode f s (ByteArray.mk (Array.replicate f.bpp 0)))
            | throw s!"a texture atomic {aop} of type {repr ty}"
          pure { ans := .now (some u) (.one { lvl := .gen }), fnds, dyn := dyn', ms }

/-- The answer to call `name` with result type `ty` (resolved), operands `args` (one of them a
texture handle) and their shadows `shs`, on a tainted path when `pt` (`texture.make`). `zero`:
the zero value of a type. -/
def call (name : String) (ty : Ty) (args : Array Val) (shs : Array Shd) (pt : Bool)
    (zero : Ty → Option Val) (tid : Nat := 0) (tg lid : Dim3 := default) (line : Nat := 0) :
    Except String Out := do
  let parts := name.splitOn "."
  let head := parts.getD 1 ""
  let quals := parts.drop 2
  let (op, tname, isDepth) := splitTexName head
  if parts.head? != some "air" || tname.isEmpty then throw s!"a call of {name} on a texture"
  if op == "fence" && (type? tname).isSome then return { ans := .now none .exact, dyn, ms }
  -- undef operands are zero (the interpreter's constants); poison is not modelled here
  let args := args.map Eval.choose
  if args.any Eval.hasPoisonOrUndef then throw s!"a poison operand of {name}"
  -- `_texture`: a handle with an exact shadow, of a texture the case describes
  let some k := (args[0]?).bind (handle? txs) | throw s!"{name} of a texture the finder cannot identify"
  if !((shs[0]?).all Shd.clean) then throw s!"{name} of a texture the finder cannot identify"
  let t := txs[k]!
  let sample := (op == "sample" || op == "gather" || op == "sample_compare" || op == "gather_compare") &&
    (type? tname).isSome
  if !sample && (type? tname).isNone then throw s!"texture call {name}"
  if op == "is_null" then
    let .int w := ty | throw s!"{name} of type {repr ty}"
    return { ans := .now (some (.int w (if t.bound then 0 else 1))) .exact, dyn, ms }
  if !t.described then throw s!"{name} of {t.name}, which is not bound or not recorded"
  if sample then
    -- filtering is not modelled: zero, approximate; detect sample-vs-write races in the epoch
    let validSampleTy := match ty with
      | .struct (.vec .. :: _) _ | .struct (.float _ :: _) _ => true
      | _ => false
    if !validSampleTy then throw s!"texture sample returning {repr ty}"
    let some z := zero ty | throw "zero value"
    let coordIdx := if isDepth && (op == "sample_compare" || op == "gather_compare") then 3 else 2
    let mut fnds : Array TF := match (shs[coordIdx]?).bind firstBad with
      | some b => #[TF.bad b "texture sample coordinate" .address
          "; SUSPECT: the sampler defines out-of-range coordinates"]
      | none => #[]
    if let some wa := dyn.writes.toList.findSome? fun (wk, was) =>
        if wk.1 == k then was.find? (fun w => w.tid != tid) else none then
      fnds := fnds.push (.race false true k #[0, 0] 0 0 wa.tg wa.lid wa.line false)
    let dyn := { dyn with samples := pushAcc dyn.samples k { tid, line, tg, lid, exact := false } }
    return { ans := .now (some z) (.many #[.one { lvl := .apx }, .one { lvl := .apx }]), fnds, dyn, ms }
  if op.startsWith "get_" then return ← query dyn ms t (op.drop 4).toString ty args shs
  if op == "read" || op == "write" then
    return ← access txs dyn ms k t (op == "read") tname quals ty args shs pt isDepth tid tg lid line
  if let some aop := texAtomicOp? op then
    return ← atomicAccess txs dyn ms k t aop tname quals ty args shs pt tid tg lid line
  throw s!"texture call {name}"

end

/-! ## Tainted regions (`Machine.taint_writes`) -/

section
variable {σ : Type} (env : Env σ) (ops : Ops σ) (p : Prog)

/-- At a conditional branch `ins` of thread `t` (memory `m`, register shadows `ts`, function
`mf`) that enters a tainted region (`Path.branch`): the texture writes of the region's may-write
set taint their textures (`taint_writes` reaching `tex.taint_all`), in the order the interpreter
walks the set. A write with an exact target (`descExact`) is no texture's; the walk ends where
the interpreter taints everything and returns (`_taint_all`: unknown roots, or a root whose
shadow is not exact). An exact target without an allocation (null, or a raw GPU address the
interpreter may place in a recorded buffer) before a texture's write stops the finder. -/
def atBranch (txs : Array Tex) (mf : MFn) (t : Thread) (m : σ) (ts : TSh) (ins : PI) (dyn : Dyn)
    (ms : MemShs) : Except String (Dyn × MemShs) := do
  let some c := (match ins.op with
    | .condbr c .. | .switch c .. => some c
    | _ => none) | return (dyn, ms)
  let bb := mf.blockOf.getD t.pc 0
  if !(ts.path.branch mf.info t.depth bb (shOf ts.regs c).summary).2 then return (dyn, ms)
  let root : Root → Val × Bool
    | .param i => (t.regs.getD (i + 1) unset, (ts.regs.getD (i + 1) .exact).clean)
    | .global g => ((env.global? g).getD unset, true)
  let texOf (d : Desc) : Bool := d.roots.any (·.any fun r => isHandle txs (root r).1)
  let ds := mf.rwrites.getD bb #[]
  if !ds.any texOf then return (dyn, ms)
  let scratch := scratchRegs env ops p mf t m
  let mut dyn := dyn
  let mut ms := ms
  for i in [0:ds.size] do
    let d := ds[i]!
    match descExact env mf t.regs ts.regs scratch d with
    | some (q, _) =>
      if q.alloc == 0 && (ds.extract i ds.size).any texOf then
        throw "a tainted region's exact write without an allocation before a texture write"
    | none =>
      let some rs := d.roots | break
      if rs.any fun r => !(root r).2 then break
      for r in rs do
        if let some k := handle? txs (root r).1 then
          (dyn, ms) := taintAll txs k dyn ms
  return (dyn, ms)

end

/-! ## What the model is -/

theorem readSh_false {b : Bool} (h : readSh b = readSh false) : b = false := by
  cases b
  · rfl
  · simp [readSh] at h

/-- **An exact texel is the launch's.** A backed read gives an exact value only when the texel
was exact before the read (`pre`: not dirty, not written, exact bytes), the access is not
tainted, and the bytes the load returned are the ones the span held at the launch's start. -/
theorem texel_exact {f : Format} {s : Shader} {ty : Ty} {pre taint : Bool} {snap bs : ByteArray}
    {v : Val} (h : texel f s ty pre taint snap bs = .ok (v, readSh false)) :
    pre = true ∧ taint = false ∧ (bs.extract 0 f.bpp).data = snap.data := by
  unfold texel at h
  by_cases hc : (pre && (bs.extract 0 f.bpp).data != snap.data) = true
  · simp only [hc, ite_true] at h; cases h
  · simp only [hc, Bool.false_eq_true, ite_false] at h
    by_cases hn : ((decode f s (bs.extract 0 f.bpp)).any nanLane) = true
    · simp only [hn, ite_true] at h; cases h
    · simp only [hn, Bool.false_eq_true, ite_false] at h
      split at h
      · simp only [pure, Except.pure] at h
        have hs : (!pre || taint) = false := readSh_false (Prod.mk.inj (Except.ok.inj h)).2
        simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hs
        refine ⟨hs.1, hs.2, ?_⟩
        simp only [hs.1, Bool.true_and, bne_iff_ne, ne_eq, Decidable.not_not] at hc
        exact hc
      · cases h

/-- **Unsigned channels are read as they are.** -/
theorem decode_uint (f : Format) (raw : ByteArray) (hk : f.kind = .uint) (i : Nat) (hi : i < f.n)
    (h4 : i < 4) :
    (decode f .uint raw)[i]? = some (.int 32 (leAt raw (i * (f.bits / 8)) (f.bits / 8)).toUInt64) := by
  simp [decode, h4, hi, channel, hk]

/-- **A texture write's unsigned channels saturate** (`texture.encode`). -/
theorem store_uint (f : Format) (s : Shader) (x : UInt64) (hk : f.kind = .uint) :
    store f s (.int 32 x) = some (min x.toNat (2 ^ f.bits - 1)) := by
  simp [store, hk]

end AIRLean.Sem.Texture
