import Lean.Data.Json
import AIRLean.IR.Metallib
import AIRLean.IR.Bitcode
import AIRLean.Rec.Sha256
import AIRLean.JsonUtil

/-! # `metallibparse` CLI Entrypoint
Parses `.metallib` (`MTLB`) or `.air`/`.bc` (`BC\xC0\xDE` / `0x0B17C0DE`) via
`AIRLean.IR.Metallib.parse` and `AIRLean.IR.Bitcode.decode` and emits JSON. -/

namespace AIRLean.Cmd.MetallibParse

open Lean AIRLean.IR AIRLean.Rec AIRLean.JsonUtil

private def bcEntryJson (name kind : String) (bcOffset bcSize : Nat) (m : Bitcode.BitcodeModule)
    (numBB numInst : Nat) (sha : String)
    (rawType : Option (Option Nat) := none) (hashVerified : Option (Option Bool) := none) : Json :=
  Json.mkObj <|
    [("name", .str name), ("kind", .str kind)] ++
    jOptField "raw_type" jOptNat rawType ++
    [("bc_offset", Json.num bcOffset), ("bc_size", Json.num bcSize),
     ("triple", .str m.triple), ("datalayout", .str m.datalayout),
     ("num_types", Json.num m.numTypes), ("num_functions", Json.num m.numFunctions),
     ("num_function_blocks", Json.num m.numFunctionBlocks),
     ("num_basic_blocks", Json.num numBB), ("num_inst_records", Json.num numInst),
     ("num_records", Json.num m.numTotalRecords), ("num_blocks", Json.num m.numBlocks),
     ("symbols", .arr (m.symbols.map .str)), ("sha256", .str sha)] ++
    jOptField "hash_verified" jOptBool hashVerified

private def parseMetallibJson (bytes : ByteArray) : Except String Json := do
  let lib ← Metallib.parse bytes
  let fnJsons ← lib.functions.mapM fun fn => do
    let m ← (Bitcode.decode fn.bitcode).mapError fun e => s!"bitcode decode failed for '{fn.name}': {e}"
    pure (bcEntryJson fn.name fn.kind.toString fn.bcOffset fn.bcSize m m.numBasicBlocks m.numInstRecords
      fn.sha256Hex (some (fn.rawType.map (·.toNat))) (some fn.hashVerified))
  let h := lib.header
  pure <| jOk [
    ("format", .str "metallib"), ("magic", .str "MTLB"),
    ("version", .str s!"{h.versionMajor.toNat}.{h.versionMinor.toNat}"),
    ("version_major", Json.num h.versionMajor.toNat), ("version_minor", Json.num h.versionMinor.toNat),
    ("platform", Json.num h.platform.toNat), ("file_size", Json.num h.fileSize),
    ("unique_names", .bool (Metallib.hasUniqueNames lib)),
    ("all_hashes_verified", .bool (Metallib.verifyAllHashes lib)),
    ("functions", .arr fnJsons.toArray)]

private def parseBitcodeJson (bytes : ByteArray) : Except String Json := do
  let m ← Bitcode.decode bytes
  let sha := Sha256.hex (Sha256.hash bytes)
  let fnJsons : Array Json :=
    if m.functionDecls.isEmpty then
      #[bcEntryJson "" "bitcode" 0 bytes.size m m.numBasicBlocks m.numInstRecords sha]
    else
      m.functionDecls.map fun fi =>
        bcEntryJson fi.name (if fi.isProto then "declaration" else "bitcode")
          0 bytes.size m fi.numBasicBlocks fi.numInstRecords sha
  pure <| jOk [
    ("format", .str "bitcode"), ("magic", .str (if m.wrapped then "0x0B17C0DE" else "BC_C0DE")),
    ("version", .str (toString m.moduleVersion)), ("wrapped", .bool m.wrapped),
    ("functions", .arr fnJsons)]

/-- Parse a `.metallib` or `.air` / `.bc` file into JSON. -/
def parseFileBytes (bytes : ByteArray) : Except String Json :=
  if Metallib.hasMagic bytes then parseMetallibJson bytes
  else if Bitcode.hasRawMagic bytes || Bitcode.hasWrapperMagic bytes then parseBitcodeJson bytes
  else .error "unrecognized file magic (expected MTLB, BC\\xC0\\xDE, or 0x0B17C0DE)"

private def processPath (path : String) : IO UInt32 := do
  let emitErr (msg : String) : IO UInt32 := do
    IO.println (Json.mkObj [("ok", .bool false), ("path", .str path), ("error", .str msg)]).compress
    return 1
  let bytes ← try IO.FS.readBinFile path catch e => return ← emitErr s!"cannot read file: {e}"
  match parseFileBytes bytes with
  | .ok j => IO.println j.compress; return 0
  | .error e => emitErr e

def main (args : List String) : IO UInt32 := do
  let usage := "usage: metallibparse <file.metallib | file.air> [...]"
  match args with
  | [] => IO.eprintln usage; return 2
  | ["--help"] | ["-h"] => IO.eprintln usage; return 0
  | paths =>
    let mut rc : UInt32 := 0
    for path in paths do
      let r ← processPath path
      if r != 0 then rc := r
    return rc

end AIRLean.Cmd.MetallibParse
