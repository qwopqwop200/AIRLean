import AIRLean.Sem.Mem
import AIRLean.Sem.Sparse

namespace AIRLean.Cmd.MemCheck

/-!
`lake exe airlean-test memcheck`: the Lean layout, GEP and memory encoding (`AIRLean.Sem.Layout`,
`AIRLean.Sem.Mem`) in batch, for the differential test against `tests/sem_ref/layout.py`
(`tests/lean/test_lean_mem.py`). One command per line on stdin, one answer per line on stdout:

* `dl STRING` → `ok`: the module's datalayout (named types are cleared)
* `type NAME T` → `ok`: a named struct type
* `layout T` → `ok SIZE ALIGN ALLOC X`, `X` = `s O1,O2,...` (struct field offsets, `s -` when
  empty), `e STRIDE` (array or vector element stride) or `-`
* `gep T K W1 B1 ... WK BK` → `ok OFFSET` (the indices as width and unsigned bits)
* `enc T V` → `ok DATA STATES` (hex bytes of the value and of the byte states)
* `dec T HEX` → `ok V` (all bytes initialised)
* `sha512 HEX` → `ok DIGEST`; `mt SEED N` → `ok X1 ... XN`: the first `N` outputs of
  `random.Random(SEED)` (`getrandbits(32)`); `page SIZE PAGE SEED TYPE TSIZE FILL K NGEN G0 G1 ...
  NWIN OFF ST HEX ... EXT` → `ok DATA STATES`: page `K` of a sparse buffer as `Machine._fill_page`
  makes it (`AIRLean.Sem.Sparse`; `-` for an empty type or fill and no extent, `EXT` = `LO,HI`)

Every non-empty line gets one answer; a failure answers `err MESSAGE`. Types and values are prefix token lists: `i W`, `half`,
`bfloat`, `float`, `double`, `void`, `label`, `metadata`, `p AS T`, `v N T`, `a N T`,
`s PACKED N T1 ... TN`, `n NAME`, `fn RET N T1 ... TN VARARG`; values `i W BITS`, `f K BITS`,
`p AS ALLOC OFF`, `v N V1 ...`, `a N V1 ...`, and `poison` / `undef` in answers.
-/

open AIRLean.IR AIRLean.Sem

abbrev P := StateT (List String) (Except String)

def tok : P String := do
  match ← get with
  | t :: ts => set ts; pure t
  | [] => throw "unexpected end of line"

def num : P Nat := do
  let t ← tok
  match t.toNat? with
  | some n => pure n
  | none => throw s!"not a number: {t}"

def int : P Int := do
  let t ← tok
  match t.toInt? with
  | some n => pure n
  | none => throw s!"not an integer: {t}"

def fkind : String → Except String FKind
  | "half" => pure .half | "bfloat" => pure .bfloat | "float" => pure .float
  | "double" => pure .double | k => throw s!"unknown float kind {k}"

partial def ty : P Ty := do
  match ← tok with
  | "i" => return .int (← num)
  | "half" => return .float .half
  | "bfloat" => return .float .bfloat
  | "float" => return .float .float
  | "double" => return .float .double
  | "void" => return .void
  | "label" => return .label
  | "metadata" => return .metadata
  | "p" => do let sp ← num; return .ptr (← ty) sp
  | "v" => do let n ← num; return .vec n (← ty)
  | "a" => do let n ← num; return .arr n (← ty)
  | "s" => do
    let packed := (← num) == 1
    let n ← num
    let mut fs := #[]
    for _ in [0:n] do fs := fs.push (← ty)
    return .struct fs.toList packed
  | "n" => return .named (← tok)
  | "fn" => do
    let r ← ty
    let n ← num
    let mut ps := #[]
    for _ in [0:n] do ps := ps.push (← ty)
    return .func r ps.toList ((← num) == 1)
  | t => throw s!"unknown type token {t}"

partial def val : P Val := do
  match ← tok with
  | "i" => do let w ← num; let x ← num; return if okWide w then wideOfNat w x else .int w x.toUInt64
  | "f" => do let k ← fkind (← tok); return .flt k (← num).toUInt64
  | "p" => do let sp ← num; let a ← num; return .ptr sp ⟨a, ← int⟩
  | "v" => do
    let n ← num
    let mut es := #[]
    for _ in [0:n] do es := es.push (← val)
    return .vec es
  | "a" => do
    let n ← num
    let mut es := #[]
    for _ in [0:n] do es := es.push (← val)
    return .agg es
  | t => throw s!"unknown value token {t}"

def fkName : FKind → String
  | .half => "half" | .bfloat => "bfloat" | .float => "float" | .double => "double"

partial def showVal : Val → String
  | .int w b => s!"i {w} {b.toNat}"
  | .wide w lo hi => s!"i {w} {wideToNat w lo hi}"
  | .flt k b => s!"f {fkName k} {b.toNat}"
  | .ptr sp p => s!"p {sp} {p.alloc} {p.off}"
  | .poison _ => "poison"
  | .undef _ => "undef"
  | .vec es => s!"v {es.size}" ++ String.join (es.toList.map (" " ++ showVal ·))
  | .agg es => s!"a {es.size}" ++ String.join (es.toList.map (" " ++ showVal ·))

def hexDigit (n : Nat) : Char := "0123456789abcdef".toList[n]!

def hex (d : ByteArray) : String :=
  String.ofList (d.toList.flatMap fun b => [hexDigit (b.toNat / 16), hexDigit (b.toNat % 16)])

def unhex (s : String) : Except String ByteArray := do
  let digit (c : Char) : Except String Nat :=
    if c.isDigit then pure (c.toNat - '0'.toNat)
    else if 'a' ≤ c ∧ c ≤ 'f' then pure (c.toNat - 'a'.toNat + 10)
    else throw s!"bad hex digit {c}"
  let cs := s.toList.toArray
  if cs.size % 2 ≠ 0 then throw "odd hex length"
  let mut out := ByteArray.empty
  for i in [0:cs.size / 2] do
    out := out.push (16 * (← digit cs[2 * i]!) + (← digit cs[2 * i + 1]!)).toUInt8
  pure out

def lift {α : Type} : R α → Except String α
  | .ok a => pure a
  | .error f => throw (reprStr f)

def run (L : Layout) (cmd : String) (args : List String) : Except String String := do
  match cmd with
  | "layout" =>
    let (t, _) ← ty.run args
    let i ← lift (L.info t)
    let x ← match L.resolve t with
      | .struct fs packed => do
        let offs ← lift (L.fieldOffsets fs packed)
        pure (if offs.isEmpty then "s -" else "s " ++ ",".intercalate (offs.map toString))
      | .arr .. | .vec .. => do pure s!"e {← lift (L.stride (L.resolve t))}"
      | _ => pure "-"
    pure s!"ok {i.size} {i.align} {i.alloc} {x}"
  | "gep" =>
    let ((t, idx), _) ← (do
      let t ← ty
      let k ← num
      let mut idx := #[]
      for _ in [0:k] do idx := idx.push ((← num), (← num).toUInt64)
      pure (t, idx.toList) : P _).run args
    pure s!"ok {← lift (L.gepOffset t idx)}"
  | "enc" =>
    let ((t, v), _) ← (do pure ((← ty), (← val)) : P _).run args
    let n := (← lift (L.info t)).size
    let (d, s) ← lift (L.encode t v n)
    let sNorm : ByteArray := ⟨s.data.map fun b => if isPtrFrag b then stInit else b⟩
    pure s!"ok {hex d} {hex sNorm}"
  | "dec" =>
    let (t, rest) ← ty.run args
    let d ← unhex (rest.headD "")
    let v ← lift (L.decode t d ⟨Array.replicate d.size stInit⟩ 0)
    pure s!"ok {showVal v}"
  | "sha512" => pure s!"ok {hex (PyRandom.sha512 (← unhex (args.headD "")))}"
  | "mt" =>
    let (seed, n) ← (do pure ((← tok), (← num)) : P _).run' args
    let mut g := PyRandom.ofString seed
    let mut out := #[]
    for _ in [0:n] do
      let (x, g') := g.next
      g := g'
      out := out.push (toString x)
    pure s!"ok {" ".intercalate out.toList}"
  | "page" =>
    let (sp, k) ← (do
      let size ← num
      let page ← num
      let seed ← tok
      let tn ← tok
      let ts ← num
      let fill ← tok
      let k ← num
      let mut gen := #[]
      for _ in [0:← num] do gen := gen.push ((← num), (← num))
      let mut windows := #[]
      for _ in [0:← num] do
        let o ← num
        let st ← num
        let b ← unhex (← tok)
        windows := windows.push (o, b, st.toUInt8)
      let extTok ← tok
      let ext ← if extTok == "-" then pure none
        else match extTok.splitOn "," with
          | [a, b] => match a.toNat?, b.toNat? with
            | some lo, some hi => pure (some (lo, hi))
            | _, _ => throw "bad extent"
          | _ => throw "bad extent"
      pure ({ size, page, seed, typeName := if tn == "-" then "" else tn, typeSize := ts,
              fill := if fill == "-" then "" else fill, gen, windows, ext : Sparse.Spec }, k) : P _).run' args
    pure s!"ok {hex (Sparse.pageData sp k)} {hex (Sparse.pageState sp k)}"
  | c => throw s!"unknown command {c}"

def main : IO UInt32 := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let mut L : Layout := {}
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let line := line.trimAscii.toString
    match line.splitOn " " |>.filter (· ≠ "") with
    | [] => pure ()
    | "dl" :: _ => L := Layout.parse (line.drop 2).toString.trimAscii.toString; stdout.putStrLn "ok"; stdout.flush
    | "type" :: name :: rest =>
      match ty.run rest with
      | .ok (t, _) => L := { L with types := (name, t) :: L.types }; stdout.putStrLn "ok"; stdout.flush
      | .error e => stdout.putStrLn s!"err {e}"; stdout.flush
    | cmd :: args =>
      match run L cmd args with
      | .ok s => stdout.putStrLn s; stdout.flush
      | .error e => stdout.putStrLn s!"err {e}"; stdout.flush
  return 0

end AIRLean.Cmd.MemCheck
