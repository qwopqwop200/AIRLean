import Lean.Data.Json
import AIRLean.IR.Metallib
import AIRLean.IR.Bitcode
import AIRLean.Rec.Sha256

/-!
# `metallibparse` CLI Entrypoint

Reads a `.metallib` (`MTLB`) or `.air` / `.bc` (raw `BC\xC0\xDE` or wrapped `0x0B17C0DE`)
binary file, parses it purely in Lean 4 via `AIRLean.IR.Metallib.parse` and
`AIRLean.IR.Bitcode.decode`, and emits structured JSON describing the container
and every embedded bitcode module.
-/

namespace AIRLean.Cmd.MetallibParse

open Lean
open AIRLean.IR
open AIRLean.Rec

private def optNatJson : Option Nat → Json
  | some n => Json.num n
  | none => .null

private def optBoolJson : Option Bool → Json
  | some b => .bool b
  | none => .null

private def fnEntryJson (fn : Metallib.MetallibFn) (m : Bitcode.BitcodeModule) : Json :=
  Json.mkObj [
    ("name", .str fn.name),
    ("kind", .str fn.kind.toString),
    ("raw_type", optNatJson (fn.rawType.map (·.toNat))),
    ("bc_offset", Json.num fn.bcOffset),
    ("bc_size", Json.num fn.bcSize),
    ("triple", .str m.triple),
    ("datalayout", .str m.datalayout),
    ("num_types", Json.num m.numTypes),
    ("num_functions", Json.num m.numFunctions),
    ("num_function_blocks", Json.num m.numFunctionBlocks),
    ("num_basic_blocks", Json.num m.numBasicBlocks),
    ("num_inst_records", Json.num m.numInstRecords),
    ("num_records", Json.num m.numTotalRecords),
    ("num_blocks", Json.num m.numBlocks),
    ("symbols", .arr (m.symbols.map .str)),
    ("sha256", .str fn.sha256Hex),
    ("hash_verified", optBoolJson fn.hashVerified)
  ]

private def decodeMetallibFunctions : List Metallib.MetallibFn → Array Json → Except String (Array Json)
  | [], acc => .ok acc
  | fn :: rest, acc =>
    match Bitcode.decode fn.bitcode with
    | .error e => .error s!"bitcode decode failed for '{fn.name}': {e}"
    | .ok m => decodeMetallibFunctions rest (acc.push (fnEntryJson fn m))

private def parseMetallibJson (bytes : ByteArray) : Except String Json :=
  match Metallib.parse bytes with
  | .error e => .error e
  | .ok lib =>
    match decodeMetallibFunctions lib.functions #[] with
    | .error e => .error e
    | .ok fnJsons =>
      let h := lib.header
      .ok <| Json.mkObj [
        ("ok", .bool true),
        ("format", .str "metallib"),
        ("magic", .str "MTLB"),
        ("version", .str s!"{h.versionMajor.toNat}.{h.versionMinor.toNat}"),
        ("version_major", Json.num h.versionMajor.toNat),
        ("version_minor", Json.num h.versionMinor.toNat),
        ("platform", Json.num h.platform.toNat),
        ("file_size", Json.num h.fileSize),
        ("unique_names", .bool (Metallib.hasUniqueNames lib)),
        ("all_hashes_verified", .bool (Metallib.verifyAllHashes lib)),
        ("functions", .arr fnJsons)
      ]

private def parseBitcodeJson (bytes : ByteArray) : Except String Json :=
  match Bitcode.decode bytes with
  | .error e => .error e
  | .ok m =>
    let sha := Sha256.hex (Sha256.hash bytes)
    let magicStr := if m.wrapped then "0x0B17C0DE" else "BC_C0DE"
    let fnJsons : Array Json :=
      if m.functionDecls.isEmpty then
        #[Json.mkObj [
          ("name", .str ""),
          ("kind", .str "bitcode"),
          ("bc_offset", Json.num 0),
          ("bc_size", Json.num bytes.size),
          ("triple", .str m.triple),
          ("datalayout", .str m.datalayout),
          ("num_types", Json.num m.numTypes),
          ("num_functions", Json.num m.numFunctions),
          ("num_function_blocks", Json.num m.numFunctionBlocks),
          ("num_basic_blocks", Json.num m.numBasicBlocks),
          ("num_inst_records", Json.num m.numInstRecords),
          ("num_records", Json.num m.numTotalRecords),
          ("num_blocks", Json.num m.numBlocks),
          ("symbols", .arr (m.symbols.map .str)),
          ("sha256", .str sha)
        ]]
      else
        m.functionDecls.map fun fi =>
          Json.mkObj [
            ("name", .str fi.name),
            ("kind", .str (if fi.isProto then "declaration" else "bitcode")),
            ("bc_offset", Json.num 0),
            ("bc_size", Json.num bytes.size),
            ("triple", .str m.triple),
            ("datalayout", .str m.datalayout),
            ("num_types", Json.num m.numTypes),
            ("num_functions", Json.num m.numFunctions),
            ("num_function_blocks", Json.num m.numFunctionBlocks),
            ("num_basic_blocks", Json.num fi.numBasicBlocks),
            ("num_inst_records", Json.num fi.numInstRecords),
            ("num_records", Json.num m.numTotalRecords),
            ("num_blocks", Json.num m.numBlocks),
            ("symbols", .arr (m.symbols.map .str)),
            ("sha256", .str sha)
          ]
    .ok <| Json.mkObj [
      ("ok", .bool true),
      ("format", .str "bitcode"),
      ("magic", .str magicStr),
      ("version", .str (toString m.moduleVersion)),
      ("wrapped", .bool m.wrapped),
      ("functions", .arr fnJsons)
    ]

/-- Parse a `.metallib` or `.air` / `.bc` file into JSON. -/
def parseFileBytes (bytes : ByteArray) : Except String Json :=
  if Metallib.hasMagic bytes then
    parseMetallibJson bytes
  else if Bitcode.hasRawMagic bytes || Bitcode.hasWrapperMagic bytes then
    parseBitcodeJson bytes
  else
    .error "unrecognized file magic (expected MTLB, BC\\xC0\\xDE, or 0x0B17C0DE)"

private def processPath (path : String) : IO UInt32 := do
  let bytes ← try
      IO.FS.readBinFile path
    catch e =>
      let err := Json.mkObj [("ok", .bool false), ("path", .str path), ("error", .str s!"cannot read file: {e}")]
      IO.println err.compress
      return 1
  match parseFileBytes bytes with
  | .ok j =>
    IO.println j.compress
    return 0
  | .error e =>
    let err := Json.mkObj [("ok", .bool false), ("path", .str path), ("error", .str e)]
    IO.println err.compress
    return 1

def main (args : List String) : IO UInt32 := do
  match args with
  | [] =>
    IO.eprintln "usage: metallibparse <file.metallib | file.air> [...]"
    return 2
  | ["--help"] | ["-h"] =>
    IO.eprintln "usage: metallibparse <file.metallib | file.air> [...]"
    return 0
  | paths =>
    let mut rc : UInt32 := 0
    for path in paths do
      let r ← processPath path
      if r != 0 then rc := r
    return rc

end AIRLean.Cmd.MetallibParse
