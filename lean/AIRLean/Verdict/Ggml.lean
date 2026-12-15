import AIRLean.Verdict.Py

/-!
# ggml audit: locations and large-offset cases

What the `ggml` rule of `Verdict/Observed.lean` reads from the harness records instead of taking
it from Python (`airlean/targets/ggml_audit`):

* `abortLoc`: `classify.abort_location`, the `file:line` of an abort message
  (`^([^\s:]+\.(c|cpp|m|mm|h)):(\d+): (.*)$` on the stripped message, the file without its
  directory; `""` when it does not match).
* `kernelLoc`: `classify.kernel_from_logs`, the first log line with a kernel name
  (`(base|name) = '([^']+)'`, `function '?(kernel_\w+)'?` or `kernel_\w+`, leftmost first).
* `largeOffset`: `cases.is_large_offset_trigger` of the case spec (`Case.spec`): some source is
  a dense `c` layout of more than 2^31 bytes (`src_bytes`, `row_bytes`, `TYPE_SIZE`, `BLOCK`), an
  `oN` view with N >= 2^31 or a `bD_N` view whose last slice starts at or past 2^31.

A location is a JSON value: `.str` the location, or `.arr #["?", text]` when the text holds a
character outside ASCII (where Python's `\s`, `\d` and `\w` are Unicode classes not modelled
here): two such locations are equal only when their texts are, and then Python's are too.

Model choices (each can only make Lean refuse what Python accepts): a spec Lean cannot read
(a number that is not ASCII digits, a character outside ASCII) or with a source type outside
`typeSize` counts as a large-offset case, whose control must be `ok`.
-/

namespace AIRLean.Verdict.Ggml
open Lean

def ascii (s : String) : Bool := s.toList.all fun c => c.toNat < 128

/-- A location computed from `text`, or the text itself when it is not ASCII. -/
def located (text : String) (f : String → String) : Json :=
  if ascii text then .str (f text) else .arr #[.str "?", .str text]

/-! ## Locations -/

def isDigit (c : Char) : Bool := '0' ≤ c && c ≤ '9'

/-- `classify.abort_location(msg)[0]` of an ASCII message. -/
def abortLocA (msg : String) : String :=
  let s := ((msg.toList.dropWhile pySpace).reverse.dropWhile pySpace).reverse   -- `str.strip()`
  match s.span (· != ':') with
  | (file, ':' :: rest) =>
    let (line, rest) := rest.span isDigit
    let ext := [".c", ".cpp", ".m", ".mm", ".h"].any fun e =>
      e.toList.length < file.length && e.toList.isSuffixOf file
    if !file.any pySpace && ext && !line.isEmpty && rest.take 2 == [':', ' '] && !rest.contains '\n' then
      String.ofList ((file.reverse.takeWhile (· != '/')).reverse) ++ ":" ++ String.ofList line
    else ""
  | _ => ""

def abortLoc (msg : String) : Json := located msg abortLocA

def word (c : Char) : Bool := c.isAlphanum || c == '_'

/-- The kernel name `_KERNEL_RE` finds first in an ASCII line (`(base|name) = '...'` or
`kernel_\w+`; `function '?(kernel_\w+)` finds the same name as the latter, later in the line). -/
def kernelIn : List Char → Option String
  | [] => none
  | l@(_ :: cs) =>
    let quoted : Option String :=
      if "base = '".toList.isPrefixOf l || "name = '".toList.isPrefixOf l then
        match (l.drop 8).span (· != '\'') with
        | (n@(_ :: _), '\'' :: _) => some (String.ofList n)
        | _ => none
      else none
    let kern : Option String :=
      if "kernel_".toList.isPrefixOf l then
        match (l.drop 7).takeWhile word with
        | [] => none
        | w => some ("kernel_" ++ String.ofList w)
      else none
    quoted.orElse fun _ => kern.orElse fun _ => kernelIn cs

/-- `classify.kernel_from_logs(logs)`: the kernel of the first line that names one, `""` if none. -/
def kernelLoc (logs : List String) : Json :=
  located (String.intercalate "\n" logs) fun _ =>
    (logs.findSome? (kernelIn ·.toList)).getD ""

/-! ## Large-offset cases -/

/-- `cases.TYPE_SIZE`. -/
def typeSize : List (String × Nat) :=
  [("f32", 4), ("f16", 2), ("bf16", 2), ("i32", 4), ("i64", 8), ("i16", 2), ("i8", 1), ("q8_0", 34),
   ("q4_0", 18), ("q4_1", 20), ("q5_0", 22), ("q5_1", 24), ("iq4_nl", 18), ("mxfp4", 17), ("q2_K", 84),
   ("q3_K", 110), ("q4_K", 144), ("q5_K", 176), ("q6_K", 210)]

/-- `cases.BLOCK`. -/
def block : List (String × Nat) :=
  [("q4_0", 32), ("q4_1", 32), ("q5_0", 32), ("q5_1", 32), ("q8_0", 32), ("iq4_nl", 32), ("mxfp4", 32),
   ("q2_K", 256), ("q3_K", 256), ("q4_K", 256), ("q5_K", 256), ("q6_K", 256)]

def two31 : Nat := 2 ^ 31

def nat? (s : String) : Option Nat :=
  if !s.isEmpty && s.toList.all isDigit then some s.toNat! else none

/-- `cases.big_layout`: `(D, N)` of `bD_N`, `(0, N)` of `oN`. -/
def bigLayout (l : String) : Option (Nat × Nat) :=
  match l.toList with
  | 'o' :: n => (nat? (String.ofList n)).map ((0 : Nat), ·)
  | 'b' :: d :: '_' :: n =>
    if '1' ≤ d && d ≤ '3' then (nat? (String.ofList n)).map ((d.toNat - 48 : Nat), ·) else none
  | _ => none

/-- Is source `p` (`type:NE0xNE1..:layout[:fill]`, `Src.text`) a large-offset trigger? `none`:
Lean cannot read it, or a dense source of a type outside `typeSize`. -/
def srcLarge (p : String) : Option Bool := do
  let f := p.splitOn ":"
  let ne ← ((f.getD 1 "").splitOn "x").mapM nat?
  let ne := (ne ++ [1, 1, 1, 1]).take 4
  let layout := match f.getD 2 "" with | "" => "c" | l => l
  if layout == "c" then
    let ty := f.headD ""
    let size ← typeSize.lookup ty
    pure (two31 < ne[0]! / (block.lookup ty).getD 1 * size * ne[1]! * ne[2]! * ne[3]!)
  else match bigLayout layout with
    | some (0, n) => pure (two31 ≤ n)
    | some (d, n) => pure (two31 ≤ (ne[d]! - 1) * n)
    | none => pure false

/-- `cases.is_large_offset_trigger(parse_spec(spec))`; `true` when Lean cannot read the spec. -/
def largeOffset (spec : String) : Bool :=
  spec.isEmpty || !ascii spec || ((spec.splitOn "|").drop 1).any fun p =>
    p != "-" && (srcLarge p).getD true

end AIRLean.Verdict.Ggml
