import AIRLean.Check.Texture
import AIRLean.Sem.MonitorCore
import AIRLean.Sem.FloatSpec

/-! Textures in the stage B finder (`Sem.Finder`). -/

namespace AIRLean.Sem.Texture
open AIRLean.IR AIRLean.Sem AIRLean.Sem.Eval AIRLean.Sem.Shadow AIRLean.Sem.Monitor
open AIRLean.Check.Texture (Tex Format Chan Shader type? format? modelled modelledAtomic
  lanesOf signedLanesOf applyOffset intVal axis? leAt readVal splitTexName texAtomicOp?
  encodeChannelFull)

def round (s : Shader) (d : UInt64) : Val :=
  match s with
  | .half => .flt .half (Float.cvtR .double .half (Float.roundE .half) d)
  | _ => .flt .float (Float.cvtR .double .float (Float.roundE .float) d)

def quot (a : Int) (b : Nat) : UInt64 :=
  FloatSpec.div .double (FloatSpec.ofInt .double a) (FloatSpec.ofInt .double b)

def channel (f : Format) (s : Shader) (c : Nat) : Val :=
  match f.kind with
  | .unorm => round s (quot c (2 ^ f.bits - 1))
  | .snorm =>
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

def nanLane : Val → Bool | .flt k b => Float.isNaN k b | _ => false

def f16rtz (a : UInt64) : UInt64 :=
  let sgn : UInt64 := if a &&& 0x80000000 != 0 then 0x8000 else 0
  if Float.isNaN .float a then 0x7E00
  else if Float.isInf .float a then sgn ||| 0x7C00
  else if a &&& 0x7FFFFFFF ≥ 0x477FE000 then sgn ||| 0x7BFF
  else
    let b := Float.cvtR .float .half (Float.roundE .half) a
    if Float.cvtR .half .float (Float.roundE .float) b &&& 0x7FFFFFFF > a &&& 0x7FFFFFFF then b - 1 else b

def store (f : Format) (s : Shader) (v : Val) : Option Nat :=
  match f.kind with
  | .unorm | .snorm => encodeChannelFull f s v
  | .float => match v with
    | .flt k b =>
      if f.bits == 16 then
        if s == .half then (if k == .half && !Float.isNaN k b then some b.toNat else none)
        else if k == .float then some (f16rtz b).toNat else none
      else if s == .half then
        if k != .half then none else if Float.isNaN k b then some 0x7FC00000
        else some (Float.cvtR .half .float (Float.roundE .float) b).toNat
      else if k == .float && !Float.isNaN k b then some b.toNat else none
    | _ => none
  | .uint => match v with | .int 32 x => some (min x.toNat (2 ^ f.bits - 1)) | _ => none
  | .sint => match v with
    | .int 32 x =>
      if f.bits == 32 then some x.toNat else
      let sv : Int := if x ≥ 0x80000000 then (x.toNat : Int) - 2 ^ 32 else x.toNat
      let h : Int := 2 ^ (f.bits - 1)
      some ((max (-h) (min (h - 1) sv)) % (2 ^ f.bits : Int)).toNat
    | _ => none

def encode (f : Format) (s : Shader) (vals : Array Val) : Option ByteArray := do
  if f.srgb || vals.size < f.n then none
  let w := f.bits / 8
  let ordered := if f.bgra && f.kind == .unorm && vals.size ≥ 4 then
    #[vals[2]!, vals[1]!, vals[0]!, vals[3]!] else vals.extract 0 f.n
  let cs ← ordered.mapM (store f s)
  pure ⟨cs.foldl (fun bs c => bs ++ (Array.range w).map fun i => (c >>> (8 * i)).toUInt8) #[]⟩

abbrev TexKey := Nat × Nat × Nat × Nat × Nat × Nat

structure TexAcc where
  tid : Nat
  line : Nat
  tg : Dim3
  lid : Dim3
  exact : Bool := true
  val : Option ByteArray := none
  isAtomic : Bool := false
  deriving Inhabited

private def sameTexAcc (a b : TexAcc) : Bool :=
  a.tid == b.tid && a.line == b.line && a.exact == b.exact && a.isAtomic == b.isAtomic &&
  (match a.val, b.val with | none, none => true | some x, some y => x.data == y.data | _, _ => false)

private def pushAcc {κ : Type} [BEq κ] [Hashable κ]
    (m : Std.HashMap κ (Array TexAcc)) (k : κ) (acc : TexAcc) : Std.HashMap κ (Array TexAcc) :=
  let arr := m.getD k #[]
  if arr.any (sameTexAcc · acc) then m else m.insert k (arr.push acc)

structure Dyn where
  written : Std.HashSet TexKey := {}
  dirty : Std.HashSet Nat := {}
  reads : Std.HashMap TexKey (Array TexAcc) := {}
  writes : Std.HashMap TexKey (Array TexAcc) := {}
  samples : Std.HashMap Nat (Array TexAcc) := {}
  deriving Inhabited

def Dyn.clearRaces (d : Dyn) : Dyn := { d with reads := {}, writes := {}, samples := {} }

def handle? (txs : Array Tex) : Val → Option Nat
  | .ptr _ q => if q.off == 0 then txs.findIdx? (·.alloc == q.alloc) else none
  | _ => none

def isHandle (txs : Array Tex) (v : Val) : Bool := (handle? txs v).isSome

def taintAll (txs : Array Tex) (k : Nat) (dyn : Dyn) (ms : MemShs) : Dyn × MemShs :=
  let dyn := { dyn with dirty := dyn.dirty.insert k }
  match (txs[k]?).bind (·.back) with
  | some (l, _, snap) => (dyn, ms.modify l.alloc fun (s, as) => (s.taint l.off snap.size, as))
  | none => (dyn, ms)

inductive TF where
  | bad (s : Sh) (use : String) (u : Rules.Use) (note : String)
  | oob (write : Bool) (k : Nat) (coord : Array Nat) (lod slice : Nat)
  | race (write otherWrite : Bool) (k : Nat) (coord : Array Nat) (lod slice : Nat)
      (otherTg otherLid : Dim3) (otherLine : Nat) (exact : Bool)

inductive Ans where
  | now (v : Option Val) (s : Shd)
  | texel (l : Group.Loc) (n : Nat) (k : ByteArray → Except String (Val × Shd))
  | write (l : Group.Loc) (bs : ByteArray)
  | rmw (l : Group.Loc) (n : Nat) (upd : ByteArray → Except String (ByteArray × Option Val × Shd))

structure Out where
  ans : Ans
  fnds : Array TF := #[]
  dyn : Dyn
  ms : MemShs
  rt : Bool := false

private def firstBadAux : Nat → Shd → Option Sh
  | 0, _ => none
  | _, .one x => if x.bad.isSome then some x else none
  | fuel + 1, .many xs => xs.findSome? (firstBadAux fuel)

def firstBad (s : Shd) : Option Sh := firstBadAux 10000 s

private def taintedAux : Nat → Shd → Bool
  | 0, _ => true
  | _, .one x => !x.isExact || x.bad.any (·.taint)
  | fuel + 1, .many xs => xs.any (taintedAux fuel)

def tainted (s : Shd) : Bool := taintedAux 10000 s

def readSh (t : Bool) : Shd := .many #[.one (if t then { lvl := .gen } else {}), .one { lvl := .gen }]

def texel (f : Format) (s : Shader) (ty : Ty) (pre taint : Bool) (snap bs : ByteArray) :
    Except String (Val × Shd) := do
  let raw := bs.extract 0 f.bpp
  if pre && raw.data != snap.data then throw "a texel an exact store changed"
  let lanes := decode f s raw
  if lanes.any nanLane then throw "a texture read of a NaN"
  let some v := readVal ty lanes | throw s!"a texture read of type {repr ty}"
  pure (v, readSh (!pre || taint))

private structure AccessPrep where
  coord : Array Nat
  lod : Nat
  sl : Nat
  taint : Bool
  inb : Bool
  key : TexKey
  fnds : Array TF

private def prepAccess (k : Nat) (t : Tex) (errPrefix badOp : String) (read hasLod : Bool)
    (pos : List (String × Nat)) (args : Array Val) (shs : Array Shd) (pt : Bool) : Except String AccessPrep := do
  let arg (n : String) : Option Val := (pos.lookup n).bind (args[·]?)
  let sh (n : String) : Option Shd := (pos.lookup n).bind (shs[·]?)
  let int (n : String) : Except String Nat := match arg n with
    | none => pure 0
    | some v => match intVal v with | some x => pure x | none => throw s!"{errPrefix}'s {n}"
  let some rawCoord := (arg "coord").bind lanesOf | throw s!"{errPrefix}'s coordinate"
  let off? ← match arg "offset" with
    | none => pure none
    | some ov => match signedLanesOf ov with | some o => pure (some o) | none => throw s!"{errPrefix}'s offset"
  let sl ← int "slice"
  let lod ← if hasLod then int "lod" else pure 0
  let cs := (if hasLod then ["coord", "slice", "lod", "offset"] else ["coord", "slice", "offset"]).filterMap sh
  let mut fnds : Array TF := #[]
  if let some b := cs.findSome? firstBad then
    fnds := fnds.push (.bad b s!"texture coordinate of {badOp} of {t.name}" .address
      "; SUSPECT: MSL defines out-of-range texture accesses")
  let taint := pt || cs.any tainted
  let (coord, negOff) := match applyOffset rawCoord off? with | some c => (c, false) | none => (rawCoord, true)
  let inb := !negOff && (!hasLod || lod < t.mips) && sl < t.sliceCount &&
    (coord.toList.zip (List.range 3)).all fun (c, i) => c < t.extent lod i
  if !inb then fnds := fnds.push (.oob (!read) k coord lod sl)
  pure { coord, lod, sl, taint, inb, key := (k, coord.getD 0 0, coord.getD 1 0, coord.getD 2 0, sl, lod), fnds }

private def texAt0 (coord : Array Nat) (bpp : Nat) (l0 : Group.Loc) (bpr : Nat) : Nat × Group.Loc :=
  let r := coord.getD 1 0 * bpr + coord.getD 0 0 * bpp; (r, l0.add r)

section
variable (txs : Array Tex) (dyn : Dyn) (ms : MemShs)

private def taintIf (taint : Bool) (k : Nat) (dyn : Dyn) (ms : MemShs) : Dyn × MemShs :=
  if taint then taintAll txs k dyn ms else (dyn, ms)

def query (t : Tex) (what : String) (ty : Ty) (args : Array Val) (shs : Array Shd) : Except String Out := do
  let axis := axis? what
  if axis.isNone && !["num_mip_levels", "array_size", "num_samples"].contains what then throw s!"texture query get_{what}"
  let .int w := ty | throw s!"get_{what} of type {repr ty}"
  let some lod := (match args[1]? with | some v => intVal v | none => some 0) | throw s!"get_{what}'s mip level"
  let sh := !((shs[1]?).all Shd.clean)
  let (v, sh) := match what, axis with
    | "num_mip_levels", _ => (t.mips, sh) | "array_size", _ => (t.slices, sh) | "num_samples", _ => (t.samples, sh)
    | _, some k => if lod < t.mips then (t.extent lod k, sh) else (0, true)
    | _, none => (0, sh)
  pure { ans := .now (some (.int w (v.toUInt64 &&& mask w))) (if sh then .one { lvl := .gen } else .exact), dyn, ms }

private def checkWriteValue (t : Tex) (f : Format) (pos : List (String × Nat))
    (args : Array Val) (shs : Array Shd) (errMsg : String) (fnds : Array TF) :
    Except String (Array Val × Option Shd × Array TF) := do
  let some (.vec vals) := (pos.lookup "value").bind (args[·]?) | throw errMsg
  let stored := match (pos.lookup "value").bind (shs[·]?) with
    | some (.many xs) => some (Shd.many (xs.extract 0 f.n)) | x => x
  let fnds := match stored.bind firstBad with
    | some b => fnds.push (.bad b s!"value stored to {t.name}" .store "") | none => fnds
  pure (vals, stored, fnds)

private def recordWriteRaces (k : Nat) (p : AccessPrep) (tid line : Nat) (tg lid : Dim3)
    (isAtomic : Bool) (wBytes : Option ByteArray) (fnds : Array TF) (dyn : Dyn) : Array TF × Dyn := Id.run do
  if !p.inb then return (fnds, dyn)
  let mut fnds := fnds
  let other (a : TexAcc) := a.tid != tid && (!isAtomic || !a.isAtomic)
  for wa in dyn.writes.getD p.key #[] do
    if other wa then
      let exact := !isAtomic && !p.taint && wa.exact && match wa.val, wBytes with
        | some a, some b => a.data != b.data | _, _ => false
      fnds := fnds.push (.race true true k p.coord p.lod p.sl wa.tg wa.lid wa.line exact)
  for ra in dyn.reads.getD p.key #[] do
    if other ra then fnds := fnds.push (.race true false k p.coord p.lod p.sl ra.tg ra.lid ra.line (!p.taint && ra.exact))
  if let some sa := (dyn.samples.getD k #[]).find? other then
    fnds := fnds.push (.race true false k p.coord p.lod p.sl sa.tg sa.lid sa.line false)
  let dyn := { dyn with written := dyn.written.insert p.key,
                        writes := pushAcc dyn.writes p.key { tid, line, tg, lid, exact := !p.taint, val := wBytes, isAtomic } }
  return (fnds, dyn)

private def writeStoreOut (k : Nat) (t : Tex) (f : Format) (s : Shader) (p : AccessPrep)
    (vals : Array Val) (errMsg : String) (fnds : Array TF) (dyn : Dyn) (ms : MemShs) : Except String Out := do
  match t.back, p.inb with
  | some (l0, bpr, _), true =>
    let some bs := encode f s vals | throw errMsg
    let l := (texAt0 p.coord f.bpp l0 bpr).2
    let ms := ms.modify l.alloc fun (m, as) => (m.store l.off f.bpp { lvl := .gen }, as)
    let (dyn', ms) := taintIf txs p.taint k dyn ms
    pure { ans := .write l bs, fnds, dyn := dyn', ms }
  | _, _ =>
    let (dyn', ms) := taintIf txs p.taint k dyn ms
    pure { ans := .now none .exact, fnds, dyn := dyn', ms }

def access (k : Nat) (t : Tex) (read : Bool) (tname : String) (quals : List String) (ty : Ty)
    (args : Array Val) (shs : Array Shd) (pt : Bool) (isDepth : Bool := false)
    (tid : Nat := 0) (tg lid : Dim3 := default) (line : Nat := 0) : Except String Out := do
  let op := if read then "read" else "write"
  let (f, s, pos) ← modelled t read tname quals args isDepth
  let p ← prepAccess k t s!"a texture {op}" s!"a {op}" read true pos args shs pt
  let (coord, lod, sl, taint, inb, key) := (p.coord, p.lod, p.sl, p.taint, p.inb, p.key)
  let mut fnds := p.fnds
  let mut dyn := dyn
  if read then
    if inb then
      for wa in dyn.writes.getD key #[] do
        if wa.tid != tid then
          fnds := fnds.push (.race false true k coord lod sl wa.tg wa.lid wa.line (!taint && wa.exact))
      dyn := { dyn with reads := pushAcc dyn.reads key { tid, line, tg, lid, exact := !taint } }
    match t.back, inb with
    | some (l0, bpr, snap), true =>
      let (r, l) := texAt0 coord f.bpp l0 bpr
      let ex := (ms.get? l.alloc).any fun (m, _) => m.exactIn l.off f.bpp
      let pre := !dyn.dirty.contains k && !dyn.written.contains key && ex && !f.srgb
      pure { ans := .texel (GroupEval.stateLoc l) f.bpp (texel f s ty pre (taint || f.srgb) (snap.extract r (r + f.bpp))),
             fnds, dyn, ms, rt := !pre }
    | _, _ =>
      let some u := readVal ty (decode f s (ByteArray.mk (Array.replicate f.bpp 0))) | throw s!"a texture read of type {repr ty}"
      pure { ans := .now (some u) (readSh true), fnds, dyn, ms }
  else
    let (vals, stored, fnds') ← checkWriteValue t f pos args shs "a texture write's value" fnds
    let wBytes := if !taint && stored.all (fun shv => !tainted shv && (firstBad shv).isNone) then encode f s vals else none
    let (fnds'', dyn') := recordWriteRaces k p tid line tg lid false wBytes fnds' dyn
    writeStoreOut txs k t f s p vals "a texture write's value" fnds'' dyn' ms

private def texRmwLane (aop : String) (signed : Bool) (o v : UInt64) : Option UInt64 :=
  let m := mask 32; let sb : UInt64 := 0x80000000
  let le (a b : UInt64) := if signed then (a ^^^ sb) ≤ (b ^^^ sb) else a ≤ b
  (match aop with
  | "xchg" => some v | "add" => some (o + v) | "sub" => some (o - v)
  | "and" => some (o &&& v) | "or" => some (o ||| v) | "xor" => some (o ^^^ v)
  | "min" => some (if le o v then o else v) | "max" => some (if le v o then o else v)
  | _ => none).map (· &&& m)

private def atomicRetVal (ty : Ty) (lanes : Array Val) : Option Val :=
  match ty with | .vec 4 _ => some (.vec lanes) | _ => readVal ty lanes

def atomicAccess (k : Nat) (t : Tex) (aop tname : String) (quals : List String) (ty : Ty)
    (args : Array Val) (shs : Array Shd) (pt : Bool) (tid : Nat := 0) (tg lid : Dim3 := default)
    (line : Nat := 0) : Except String Out := do
  let (f, s, pos) ← modelledAtomic t aop tname quals args
  let isRead := aop == "load"
  let p ← prepAccess k t s!"a texture atomic {aop}" s!"an atomic {aop}" isRead false pos args shs pt
  let mut fnds := p.fnds
  let mut dyn := dyn
  if isRead then
    if p.inb then
      for wa in dyn.writes.getD p.key #[] do
        if !wa.isAtomic && wa.tid != tid then
          fnds := fnds.push (.race false true k p.coord 0 p.sl wa.tg wa.lid wa.line (!p.taint && wa.exact))
      dyn := { dyn with reads := pushAcc dyn.reads p.key { tid, line, tg, lid, exact := !p.taint, isAtomic := true } }
    match t.back, p.inb with
    | some (l0, bpr, snap), true =>
      let (r, l) := texAt0 p.coord f.bpp l0 bpr
      let ex := (ms.get? l.alloc).any fun (m, _) => m.exactIn l.off f.bpp
      let pre := !dyn.dirty.contains k && !dyn.written.contains p.key && ex && !f.srgb
      pure { ans := .texel (GroupEval.stateLoc l) f.bpp fun bs => do
               let raw := bs.extract 0 f.bpp
               if pre && raw.data != (snap.extract r (r + f.bpp)).data then throw "a texel an exact store changed"
               let some v := atomicRetVal ty (decode f s raw) | throw s!"a texture atomic load of type {repr ty}"
               pure (v, if !pre || p.taint then .one { lvl := .gen } else .exact),
             fnds, dyn, ms, rt := !pre }
    | _, _ =>
      let some u := atomicRetVal ty (decode f s (ByteArray.mk (Array.replicate f.bpp 0)))
        | throw s!"a texture atomic load of type {repr ty}"
      pure { ans := .now (some u) (.one { lvl := .gen }), fnds, dyn, ms }
  else
    let (vals, _, fnds') ← checkWriteValue t f pos args shs s!"a texture atomic {aop}'s value" fnds
    let (fnds'', dyn') := recordWriteRaces k p tid line tg lid true none fnds' dyn
    if aop == "store" then writeStoreOut txs k t f s p vals "a texture atomic store's value" fnds'' dyn' ms
    else
      let signed := s == .int
      match t.back, p.inb with
      | some (l0, bpr, _), true =>
        let l := (texAt0 p.coord f.bpp l0 bpr).2
        let ms := ms.modify l.alloc fun (m, as) => (m.store l.off f.bpp { lvl := .gen }, as)
        let (dyn'', ms) := taintIf txs p.taint k dyn' ms
        pure { ans := .rmw l f.bpp fun bs => do
                 let oldLanes := decode f s (bs.extract 0 f.bpp)
                 let newLanes ← (Array.range 4).mapM fun i =>
                   match (oldLanes[i]? : Option Val), (vals[i]? : Option Val) with
                   | some (.int 32 o), some (.int 32 v) =>
                     match texRmwLane aop signed o v with | some nv => pure (.int 32 nv) | none => throw s!"texture atomic {aop}"
                   | _, _ => throw s!"texture atomic {aop}"
                 let some newBs := encode f s newLanes | throw s!"texture atomic {aop} encode"
                 let ret? ← if ty == .void then pure none else
                   match atomicRetVal ty oldLanes with | some v => pure (some v) | none => throw s!"a texture atomic {aop} of type {repr ty}"
                 pure (newBs, ret?, .one { lvl := .gen }),
               fnds := fnds'', dyn := dyn'', ms }
      | _, _ =>
        let (dyn'', ms) := taintIf txs p.taint k dyn' ms
        if ty == .void then pure { ans := .now none .exact, fnds := fnds'', dyn := dyn'', ms }
        else
          let some u := atomicRetVal ty (decode f s (ByteArray.mk (Array.replicate f.bpp 0)))
            | throw s!"a texture atomic {aop} of type {repr ty}"
          pure { ans := .now (some u) (.one { lvl := .gen }), fnds := fnds'', dyn := dyn'', ms }

private def stripTexSuffix (tname : String) : String :=
  let sfx := ["_min_lod_clamp", "_grad", "_level", "_bias", "_sparse"]
  sfx.foldl (fun s su => if s.endsWith su then (s.dropEnd su.length).toString else s) tname

def normalizeTexType (tname : String) : String :=
  stripTexSuffix (stripTexSuffix tname)

def isTexCallName (name : String) : Bool :=
  if name.startsWith "air.get_null_texture_" || name.startsWith "air.get_null_depth_" then false
  else
    let parts := name.splitOn "."
    if parts.head? != some "air" then false
    else
      let (_, tname, _) := splitTexName (parts.getD 1 "")
      !tname.isEmpty && (type? (normalizeTexType tname)).isSome

private def approxShdOf : Ty → Shd
  | .struct [_, _] _ => .many #[.one { lvl := .apx }, .one { lvl := .apx }]
  | _ => .one { lvl := .apx }

private def isSampleLike (op : String) : Bool :=
  ["sample", "gather", "sample_compare", "gather_compare", "sample_grad",
   "sample_level", "sample_bias", "sample_compare_grad", "sample_compare_level"].contains op ||
  op.startsWith "sample_" || op.startsWith "gather_"

private def fallbackRead (k : Nat) (t : Tex) (ty : Ty) (args : Array Val) (shs : Array Shd)
    (zero : Ty → Option Val) (tid : Nat) (tg lid : Dim3) (line : Nat) (dyn : Dyn) (ms : MemShs) :
    Except String Out := do
  let some z := zero ty | throw s!"a texture read of type {repr ty}"
  let mut fnds : Array TF := #[]
  let coordIdx? := (List.range args.size).find? fun i => i ≥ 1 && match args[i]! with
    | .vec _ => true | _ => false
  let coordIdx := coordIdx?.getD 1
  if let some b := (shs[coordIdx]?).bind firstBad then
    fnds := fnds.push (.bad b s!"texture coordinate of a read of {t.name}" .address
      "; SUSPECT: MSL defines out-of-range texture accesses")
  if let some coord := (args[coordIdx]?).bind lanesOf then
    let inb := (coord.toList.zip (List.range 3)).all fun (c, i) => t.extent 0 i == 0 || c < t.extent 0 i
    if !inb then fnds := fnds.push (.oob false k coord 0 0)
  if let some wa := dyn.writes.toList.findSome? fun (wk, was) =>
      if wk.1 == k then was.find? (·.tid != tid) else none then
    fnds := fnds.push (.race false true k #[0, 0] 0 0 wa.tg wa.lid wa.line false)
  let dyn := { dyn with samples := pushAcc dyn.samples k { tid, line, tg, lid, exact := false } }
  pure { ans := .now (some z) (approxShdOf ty), fnds, dyn, ms }

def call (name : String) (ty : Ty) (args : Array Val) (shs : Array Shd) (pt : Bool)
    (zero : Ty → Option Val) (tid : Nat := 0) (tg lid : Dim3 := default) (line : Nat := 0) :
    Except String Out := do
  let parts := name.splitOn "."
  let (op, rawTname, isDepth) := splitTexName (parts.getD 1 "")
  let tname := normalizeTexType rawTname
  let quals := parts.drop 2
  if parts.head? != some "air" || tname.isEmpty then throw s!"a call of {name} on a texture"
  if op == "fence" && (type? tname).isSome then return { ans := .now none .exact, dyn, ms }
  let args := args.map Eval.choose
  if args.any Eval.hasPoisonOrUndef then throw s!"a poison operand of {name}"
  if (type? tname).isNone then throw s!"texture call {name}"
  let handleClean := (shs[0]?).all Shd.clean
  let nullSh : Shd :=
    if handleClean then .exact
    else match shs[0]? with
      | some s => .one (s.summary.join { lvl := .apx })
      | none => .one { lvl := .apx }
  -- Null texture handle (e.g. from `air.get_null_texture_2d` or unbound bindless slot).
  if let some (.ptr _ ⟨0, 0⟩) := args[0]? then
    if op == "is_null" then
      let .int w := ty | throw s!"{name} of type {repr ty}"
      return { ans := .now (some (.int w 1)) nullSh, dyn, ms }
    if op.startsWith "get_" then
      let .int w := ty | throw s!"{name} of type {repr ty}"
      return { ans := .now (some (.int w 0)) nullSh, dyn, ms }
    if op == "write" || ty == .void then return { ans := .now none .exact, dyn, ms }
    let some z := zero ty | throw s!"texture call {name} returning {repr ty}"
    return { ans := .now (some z) (approxShdOf ty), dyn, ms }
  -- Bindless or unidentified texture handle: handle cleanly with approx shadow (Zero-FP).
  let k? := (args[0]?).bind (handle? txs)
  let some k := (if handleClean then k? else none) | do
    if op == "is_null" then
      let .int w := ty | throw s!"{name} of type {repr ty}"
      return { ans := .now (some (.int w 0)) (if handleClean then .one { lvl := .apx } else nullSh), dyn, ms }
    if op == "write" || ty == .void then return { ans := .now none .exact, dyn, ms }
    let some z := zero ty | throw s!"{name} of a texture the finder cannot identify"
    return { ans := .now (some z) (approxShdOf ty), dyn, ms }
  let t := txs[k]!
  let sample := isSampleLike op && (type? tname).isSome
  if op == "is_null" then
    let .int w := ty | throw s!"{name} of type {repr ty}"
    return { ans := .now (some (.int w (if t.bound then 0 else 1))) .exact, dyn, ms }
  if !t.described then
    if op == "write" || ty == .void then return { ans := .now none .exact, dyn, ms }
    let some z := zero ty | throw s!"{name} of {t.name}, which is not bound or not recorded"
    return { ans := .now (some z) (approxShdOf ty), dyn, ms }
  if sample then
    let some z := zero ty | throw s!"texture sample returning {repr ty}"
    let coordIdx := if isDepth && (op == "sample_compare" || op == "gather_compare") then 3 else 2
    let mut fnds : Array TF := match (shs[coordIdx]?).bind firstBad with
      | some b => #[.bad b "texture sample coordinate" .address "; SUSPECT: the sampler defines out-of-range coordinates"]
      | none => #[]
    if let some wa := dyn.writes.toList.findSome? fun (wk, was) =>
        if wk.1 == k then was.find? (·.tid != tid) else none then
      fnds := fnds.push (.race false true k #[0, 0] 0 0 wa.tg wa.lid wa.line false)
    let dyn := { dyn with samples := pushAcc dyn.samples k { tid, line, tg, lid, exact := false } }
    return { ans := .now (some z) (approxShdOf ty), fnds, dyn, ms }
  if op.startsWith "get_" then return ← query dyn ms t (op.drop 4).toString ty args shs
  if op == "read" then
    match access txs dyn ms k t true tname quals ty args shs pt isDepth tid tg lid line with
    | .ok o => return o
    | .error _ => return ← fallbackRead k t ty args shs zero tid tg lid line dyn ms
  if op == "write" then
    return ← access txs dyn ms k t false tname quals ty args shs pt isDepth tid tg lid line
  if let some aop := texAtomicOp? op then
    return ← atomicAccess txs dyn ms k t aop tname quals ty args shs pt tid tg lid line
  throw s!"texture call {name}"

end

section
variable {σ : Type} (env : Env σ) (ops : Ops σ) (p : Prog)

def atBranch (txs : Array Tex) (mf : MFn) (t : Thread) (m : σ) (ts : TSh) (ins : PI) (dyn : Dyn)
    (ms : MemShs) : Except String (Dyn × MemShs) := do
  let some c := (match ins.op with | .condbr c .. | .switch c .. => some c | _ => none) | return (dyn, ms)
  let bb := mf.blockOf.getD t.pc 0
  if !(ts.path.branch mf.info t.depth bb (shOf ts.regs c).summary).2 then return (dyn, ms)
  let root : Root → Val × Bool
    | .param i => (t.regs.getD (i + 1) unset, (ts.regs.getD (i + 1) .exact).clean)
    | .global g => ((env.global? g).getD unset, true)
  let texOf (d : Desc) : Bool := d.roots.any (·.any fun r => isHandle txs (root r).1)
  let ds := mf.rwrites.getD bb #[]
  if !ds.any texOf then return (dyn, ms)
  let scratch := scratchRegs env ops p mf t m
  let mut dyn := dyn; let mut ms := ms
  for i in [0:ds.size] do
    let d := ds[i]!
    match descExact env mf t.regs ts.regs scratch d with
    | some (q, _) =>
      if q.alloc == 0 && (ds.extract i ds.size).any texOf then
        throw "a tainted region's exact write without an allocation before a texture write"
    | none =>
      let some rs := d.roots | break
      if rs.any fun r => !(root r).2 then break
      for r in rs do if let some k := handle? txs (root r).1 then (dyn, ms) := taintAll txs k dyn ms
  return (dyn, ms)

end

theorem readSh_false {b : Bool} (h : readSh b = readSh false) : b = false := by
  cases b <;> simp_all [readSh]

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
      · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        have hs := readSh_false h.2
        simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hs
        refine ⟨hs.1, hs.2, ?_⟩
        simp only [hs.1, Bool.true_and, bne_iff_ne, ne_eq, Decidable.not_not] at hc
        exact hc
      · cases h

theorem decode_uint (f : Format) (raw : ByteArray) (hk : f.kind = .uint) (i : Nat) (hi : i < f.n) (h4 : i < 4) :
    (decode f .uint raw)[i]? = some (.int 32 (leAt raw (i * (f.bits / 8)) (f.bits / 8)).toUInt64) := by
  simp [decode, h4, hi, channel, hk]

theorem store_uint (f : Format) (s : Shader) (x : UInt64) (hk : f.kind = .uint) :
    store f s (.int 32 x) = some (min x.toNat (2 ^ f.bits - 1)) := by
  simp [store, hk]

end AIRLean.Sem.Texture
