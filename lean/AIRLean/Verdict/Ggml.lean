import AIRLean.Verdict.Py

/-! # ggml audit: locations and large-offset cases -/

namespace AIRLean.Verdict.Ggml
open Lean

def ascii (s : String) : Bool := s.toList.all (·.toNat < 128)

def located (text : String) (f : String → String) : Json :=
  if ascii text then .str (f text) else .arr #[.str "?", .str text]

def isDigit (c : Char) : Bool := '0' ≤ c && c ≤ '9'

def abortLocA (msg : String) : String :=
  let s := ((msg.toList.dropWhile pySpace).reverse.dropWhile pySpace).reverse
  match s.span (· != ':') with
  | (file, ':' :: rest) =>
    let (line, rest) := rest.span isDigit
    let ext := [".c", ".cpp", ".m", ".mm", ".h"].any fun e => e.toList.length < file.length && e.toList.isSuffixOf file
    if !file.any pySpace && ext && !line.isEmpty && rest.take 2 == [':', ' '] && !rest.contains '\n' then
      String.ofList (file.reverse.takeWhile (· != '/')).reverse ++ ":" ++ String.ofList line
    else ""
  | _ => ""

def abortLoc (msg : String) : Json := located msg abortLocA
def word (c : Char) : Bool := c.isAlphanum || c == '_'

def kernelIn : List Char → Option String
  | [] => none
  | l@(_ :: cs) =>
    let quoted :=
      if "base = '".toList.isPrefixOf l || "name = '".toList.isPrefixOf l then
        match (l.drop 8).span (· != '\'') with | (n@(_ :: _), '\'' :: _) => some (String.ofList n) | _ => none
      else none
    let kern :=
      if "kernel_".toList.isPrefixOf l then
        match (l.drop 7).takeWhile word with | [] => none | w => some ("kernel_" ++ String.ofList w)
      else none
    quoted.orElse fun _ => kern.orElse fun _ => kernelIn cs

def kernelLoc (logs : List String) : Json :=
  located (String.intercalate "\n" logs) fun _ => (logs.findSome? (kernelIn ·.toList)).getD ""

/-- `(name, elemBytes, blockSize)` table for ggml types (`cases.TYPE_SIZE` + `cases.BLOCK`). -/
private def typeInfo : List (String × Nat × Nat) :=
  [("f32", 4, 1), ("f16", 2, 1), ("bf16", 2, 1), ("i32", 4, 1), ("i64", 8, 1), ("i16", 2, 1), ("i8", 1, 1),
   ("q8_0", 34, 32), ("q4_0", 18, 32), ("q4_1", 20, 32), ("q5_0", 22, 32), ("q5_1", 24, 32),
   ("iq4_nl", 18, 32), ("mxfp4", 17, 32), ("q2_K", 84, 256), ("q3_K", 110, 256), ("q4_K", 144, 256),
   ("q5_K", 176, 256), ("q6_K", 210, 256)]

def two31 : Nat := 2 ^ 31

def nat? (s : String) : Option Nat :=
  if !s.isEmpty && s.toList.all isDigit then some s.toNat! else none

def bigLayout (l : String) : Option (Nat × Nat) :=
  match l.toList with
  | 'o' :: n => (nat? (String.ofList n)).map ((0 : Nat), ·)
  | 'b' :: d :: '_' :: n => if '1' ≤ d && d ≤ '3' then (nat? (String.ofList n)).map ((d.toNat - 48 : Nat), ·) else none
  | _ => none

def srcLarge (p : String) : Option Bool := do
  let f := p.splitOn ":"
  let ne := ((← ((f.getD 1 "").splitOn "x").mapM nat?) ++ [1, 1, 1, 1]).take 4
  let layout := match f.getD 2 "" with | "" => "c" | l => l
  if layout == "c" then
    let (size, blk) ← typeInfo.lookup (f.headD "")
    pure (two31 < ne[0]! / blk * size * ne[1]! * ne[2]! * ne[3]!)
  else match bigLayout layout with
    | some (0, n) => pure (two31 ≤ n)
    | some (d, n) => pure (two31 ≤ (ne[d]! - 1) * n)
    | none => pure false

def largeOffset (spec : String) : Bool :=
  spec.isEmpty || !ascii spec || ((spec.splitOn "|").drop 1).any fun p => p != "-" && (srcLarge p).getD true

end AIRLean.Verdict.Ggml
