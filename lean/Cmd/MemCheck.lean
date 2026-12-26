import AIRLean.Sem.Mem
import AIRLean.Sem.Sparse
import AIRLean.Rec.Sha256
import AIRLean.Rec.Codec
import Cmd.JsonRpc

namespace AIRLean.Cmd.MemCheck

/-! `lake exe airlean-test memcheck`: batch differential oracle for Lean layout, GEP, memory
encoding, SHA-512, Mersenne Twister, and sparse buffer page fills (`AIRLean.Sem.{Layout,Mem,Sparse}`). -/

open AIRLean.IR AIRLean.Sem AIRLean.Cmd.JsonRpc

abbrev P := StateT (List String) (Except String)

def tok : P String := do
  match ← get with | t :: ts => set ts; pure t | [] => throw "unexpected end of line"

private def parseTok {α : Type} (p : String → Option α) (what : String) : P α := do
  let t ← tok
  match p t with | some x => pure x | none => throw s!"not {what}: {t}"

def num : P Nat := parseTok String.toNat? "a number"
def int : P Int := parseTok String.toInt? "an integer"

private def repN {α : Type} (n : Nat) (p : P α) : P (Array α) :=
  (List.range n).toArray.mapM fun _ => p

private def readList {α : Type} (p : P α) : P (Array α) := do repN (← num) p

private def fkindTable : List (String × FKind) :=
  [("half", .half), ("bfloat", .bfloat), ("float", .float), ("double", .double)]

def fkind (k : String) : Except String FKind :=
  match fkindTable.lookup k with | some fk => pure fk | none => throw s!"unknown float kind {k}"

def fkName (k : FKind) : String :=
  (fkindTable.find? (·.2 == k)).map (·.1) |>.getD ""

partial def ty : P Ty := do
  match ← tok with
  | "i" => return .int (← num)
  | "void" => return .void
  | "label" => return .label
  | "metadata" => return .metadata
  | "p" => let sp ← num; return .ptr (← ty) sp
  | "v" => let n ← num; return .vec n (← ty)
  | "a" => let n ← num; return .arr n (← ty)
  | "s" => let packed := (← num) == 1; return .struct (← readList ty).toList packed
  | "n" => return .named (← tok)
  | "fn" => let r ← ty; let ps ← readList ty; return .func r ps.toList ((← num) == 1)
  | t => match fkindTable.lookup t with
    | some fk => return .float fk
    | none => throw s!"unknown type token {t}"

partial def val : P Val := do
  match ← tok with
  | "i" => let w ← num; let x ← num; return if okWide w then wideOfNat w x else .int w x.toUInt64
  | "f" => let k ← fkind (← tok); return .flt k (← num).toUInt64
  | "p" => let sp ← num; let a ← num; return .ptr sp ⟨a, ← int⟩
  | "v" => return .vec (← readList val)
  | "a" => return .agg (← readList val)
  | t => throw s!"unknown value token {t}"

partial def showVal : Val → String
  | .int w b => s!"i {w} {b.toNat}"
  | .wide w lo hi => s!"i {w} {wideToNat w lo hi}"
  | .flt k b => s!"f {fkName k} {b.toNat}"
  | .ptr sp p => s!"p {sp} {p.alloc} {p.off}"
  | .poison _ => "poison"
  | .undef _ => "undef"
  | .vec es => showSeq "v" es
  | .agg es => showSeq "a" es
where
  showSeq (tag : String) (es : Array Val) : String :=
    s!"{tag} {es.size}" ++ String.join (es.toList.map (" " ++ showVal ·))

abbrev hex := AIRLean.Rec.Sha256.hex
abbrev unhex := AIRLean.Rec.Codec.unhex

def lift {α : Type} : R α → Except String α
  | .ok a => pure a
  | .error f => throw (reprStr f)

def run (L : Layout) (cmd : String) (args : List String) : Except String String := do
  match cmd with
  | "layout" =>
    let (t, _) ← ty.run args
    let i ← lift (L.info t)
    let x ← match L.resolve t with
      | .struct fs packed =>
        let offs ← lift (L.fieldOffsets fs packed)
        pure (if offs.isEmpty then "s -" else "s " ++ ",".intercalate (offs.map toString))
      | .arr .. | .vec .. => pure s!"e {← lift (L.stride (L.resolve t))}"
      | _ => pure "-"
    pure s!"ok {i.size} {i.align} {i.alloc} {x}"
  | "gep" =>
    let ((t, idx), _) ← (do pure (← ty, (← readList (do pure (← num, (← num).toUInt64))).toList) : P _).run args
    pure s!"ok {← lift (L.gepOffset t idx)}"
  | "enc" =>
    let ((t, v), _) ← (do pure (← ty, ← val) : P _).run args
    let (d, s) ← lift (L.encode t v (← lift (L.info t)).size)
    let sNorm : ByteArray := ⟨s.data.map fun b => if isPtrFrag b then stInit else b⟩
    pure s!"ok {hex d} {hex sNorm}"
  | "dec" =>
    let (t, rest) ← ty.run args
    let d ← unhex (rest.headD "")
    pure s!"ok {showVal (← lift (L.decode t d ⟨Array.replicate d.size stInit⟩ 0))}"
  | "sha512" => pure s!"ok {hex (PyRandom.sha512 (← unhex (args.headD "")))}"
  | "mt" =>
    let (seed, n) ← (do pure (← tok, ← num) : P _).run' args
    let mut g := PyRandom.ofString seed
    let mut out := #[]
    for _ in [0:n] do
      let (x, g') := g.next
      g := g'; out := out.push (toString x)
    pure s!"ok {" ".intercalate out.toList}"
  | "page" =>
    let (sp, k) ← (do
      let size ← num; let page ← num; let seed ← tok; let tn ← tok
      let ts ← num; let fill ← tok; let k ← num
      let gen ← readList (do pure (← num, ← num))
      let windows ← readList (do let o ← num; let st ← num; pure (o, ← unhex (← tok), st.toUInt8))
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
  let lRef ← IO.mkRef ({} : Layout)
  runLinesIO fun line => do
    let L ← lRef.get
    match line.splitOn " " |>.filter (· ≠ "") with
    | [] => pure none
    | "dl" :: _ =>
      lRef.set (Layout.parse (line.drop 2).toString.trimAscii.toString); pure (some "ok")
    | "type" :: name :: rest =>
      match ty.run rest with
      | .ok (t, _) => lRef.set { L with types := (name, t) :: L.types }; pure (some "ok")
      | .error e => pure (some s!"err {e}")
    | cmd :: args =>
      pure (some (match run L cmd args with | .ok s => s | .error e => s!"err {e}"))

end AIRLean.Cmd.MemCheck
