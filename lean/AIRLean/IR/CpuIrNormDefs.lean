import Lean.Data.Json
import AIRLean.JsonUtil
import AIRLean.IR.Parse

/-!
# Runtime definitions for CPU LLVM-IR → AIRLean Typed-Pointer Normalizer (`IR/CpuIrNormDefs`)
-/

namespace AIRLean.IR.CpuIrNorm
open Lean AIRLean.JsonUtil

def normalizeWsChar (c : Char) : Char := if c == '\t' || c == '\r' then ' ' else c
def normalizeWs (cs : List Char) : List Char := cs.map normalizeWsChar
def isIdentChar (c : Char) : Bool := c.isAlphanum || c == '_' || c == '.'
def isDigitChar (c : Char) : Bool := '0' ≤ c && c ≤ '9'

def matchChars : List Char → List Char → Option (List Char)
  | [], cs => some cs
  | _ :: _, [] => none
  | p :: ps, c :: cs => if p == c then matchChars ps cs else none

def dropParenSpan : List Char → Nat → Option (List Char)
  | [], _ => none
  | c :: cs, depth =>
    if c == '(' then dropParenSpan cs (depth + 1)
    else if c == ')' then if depth ≤ 1 then some cs else dropParenSpan cs (depth - 1)
    else dropParenSpan cs depth

def dropDigits : List Char → List Char
  | [] => []
  | c :: cs => if isDigitChar c then dropDigits cs else c :: cs

def nextIsBoundary : List Char → Bool
  | [] => true
  | c :: _ => !isIdentChar c

def hostParamAttrNames : List String :=
  ["dereferenceable_or_null", "dereferenceable", "alignstack", "align",
   "captures", "initializes", "range", "memory"]

def hostAttrWordNames : List String :=
  ["dso_local", "noundef", "nocapture", "nonnull", "readonly", "writeonly",
   "readnone", "noalias", "nofree", "nosync", "willreturn", "signext",
   "zeroext", "inreg", "returned", "immarg", "byval", "sret", "nest",
   "swiftself", "swifterror", "writable", "dead_on_unwind", "dead_on_return"]

def matchParamAttr : List String → List Char → Option (List Char)
  | [], _ => none
  | nm :: nms, cs =>
    match (matchChars (nm.toList ++ ['(']) cs).bind (dropParenSpan · 1) with
    | some rest => some rest
    | none => matchParamAttr nms cs

def matchWordAttr : List String → List Char → Option (List Char)
  | [], _ => none
  | nm :: nms, cs =>
    if nm.isEmpty then matchWordAttr nms cs
    else match matchChars nm.toList cs with
      | some rest => if nextIsBoundary rest then some rest else matchWordAttr nms cs
      | none => matchWordAttr nms cs

def consumeDigitsAtBoundary : List Char → Option (List Char)
  | d :: ds =>
    if isDigitChar d then
      let rest := dropDigits ds
      if nextIsBoundary rest then some rest else none
    else none
  | [] => none

def matchAlignAttr (cs : List Char) : Option (List Char) :=
  (matchChars ['a', 'l', 'i', 'g', 'n', ' '] cs).bind consumeDigitsAtBoundary

def matchGroupAttr (cs : List Char) : Option (List Char) :=
  (matchChars ['#'] cs).bind consumeDigitsAtBoundary

def matchAlignOrGroupAttr (cs : List Char) : Option (List Char) :=
  matchAlignAttr cs <|> matchGroupAttr cs

def matchHostAttrAt (cs : List Char) : Option (List Char) :=
  matchParamAttr hostParamAttrNames cs <|> matchAlignOrGroupAttr cs <|> matchWordAttr hostAttrWordNames cs

def stripHostPassAuxFuel : Nat → Bool → List Char → List Char
  | 0, _, cs => cs
  | _, _, [] => []
  | fuel + 1, prevIdent, c :: rest =>
    if c == ' ' then
      match rest with
      | [] => []
      | c2 :: rest2 =>
        if c2 == ' ' || c2 == ',' || c2 == ')' then stripHostPassAuxFuel fuel false (c2 :: rest2)
        else ' ' :: stripHostPassAuxFuel fuel false (c2 :: rest2)
    else if !prevIdent then
      match matchHostAttrAt (c :: rest) with
      | some after => stripHostPassAuxFuel fuel false after
      | none => c :: stripHostPassAuxFuel fuel (isIdentChar c) rest
    else c :: stripHostPassAuxFuel fuel (isIdentChar c) rest

def stripHostPassAux (prevIdent : Bool) (cs : List Char) : List Char :=
  stripHostPassAuxFuel cs.length prevIdent cs

def stripHostPass : List Char → List Char
  | ' ' :: rest => stripHostPassAux false rest
  | cs => stripHostPassAux false cs

def stripHostFix : Nat → List Char → List Char
  | 0, cs => cs
  | fuel + 1, cs => let cs' := stripHostPass cs; if cs' == cs then cs else stripHostFix fuel cs'

def stripHostAttrs (s : String) : String :=
  let ws := normalizeWs s.toList
  String.ofList (stripHostFix ws.length ws)

/-! ## LLVM 15–20 Opaque-`ptr` CPU IR Parsing, Pointer Inference & Rewriting -/

structure NormalizedFunction where
  name : String
  retType : String
  params : List (String × String)
  irText : String
  deriving Repr, BEq, DecidableEq

structure NormalizedModule where
  irText : String
  functions : List NormalizedFunction
  valid : Bool
  parseError : Option String := none
  deriving Repr, BEq, DecidableEq

def skipPrefixes : List String :=
  ["source_filename", "target datalayout", "target triple", "attributes #", "!", ";", "declare "]

def shouldSkipLine (line : String) : Bool :=
  let s := line.trimAscii.toString; s.isEmpty || skipPrefixes.any (fun p => s.startsWith p)

def linkageQualifiers : List String :=
  ["dso_local", "internal", "private", "weak", "weak_odr", "linkonce", "linkonce_odr",
   "external", "hidden", "protected", "local_unnamed_addr", "unnamed_addr",
   "ccc", "fastcc", "swiftcc", "noundef", "zeroext", "signext", "inreg", "noalias", "nonnull"]

def instFlags : List String := ["disjoint", "nneg", "samesign"]

private def splitWs (s : String) : List String := (s.splitOn " ").filter (!·.isEmpty)

private def splitLastTok (s : String) : Option (String × String) :=
  match (splitWs s.trimAscii.toString).reverse with
  | last :: revInit => some (" ".intercalate revInit.reverse, last)
  | [] => none

private def stripPrefixTrim (pfx s : String) : Option String :=
  if s.startsWith pfx then some (s.drop pfx.length).toString.trimAscii.toString else none

private def stripVolatile (s : String) : Bool × String :=
  match stripPrefixTrim "volatile " s with | some r => (true, r) | none => (false, s)

private def fmtTail (parts : List String) : String :=
  if parts.isEmpty then "" else ", " ++ ", ".intercalate parts

def splitTopCommas (text : String) : List String :=
  let rec go : List Char → Nat → List Char → List String → List String
    | [], _, cur, acc =>
      let piece := (String.ofList cur.reverse).trimAscii.toString
      (if piece.isEmpty then acc else piece :: acc).reverse
    | c :: cs, depth, cur, acc =>
      if c == ',' && depth == 0 then
        let piece := (String.ofList cur.reverse).trimAscii.toString
        go cs 0 [] (if piece.isEmpty then acc else piece :: acc)
      else
        let depth' :=
          if c == '(' || c == '[' || c == '{' || c == '<' then depth + 1
          else if c == ')' || c == ']' || c == '}' || c == '>' then depth - 1
          else depth
        go cs depth' (c :: cur) acc
  go text.toList 0 [] []

def stripMeta (line : String) : String :=
  let kept := (splitTopCommas ((line.splitOn ";").headD "")).filter fun p => !(p.trimAscii.toString.startsWith "!")
  (", ".intercalate kept).trimAsciiEnd.toString

def stripInstFlags (line : String) : String :=
  " ".intercalate ((splitWs line).filter fun t =>
    !(instFlags.contains t) && !(t.startsWith "#" && t.length > 1 && (t.drop 1).toString.all isDigitChar))

def typedPtr (elemTy : String) (addrspace : Nat) : String :=
  let e := elemTy.trimAscii.toString
  if addrspace == 0 then s!"{e}*" else s!"{e} addrspace({addrspace})*"

def cleanParam (paramStr : String) : String × String :=
  let s := stripHostAttrs paramStr
  match splitLastTok s with
  | some (ty, nm) => if nm.startsWith "%" then (ty, nm) else (s, "")
  | none => ("", "")

def parseDefineHeader (line : String) : Option (String × String × List (String × String)) := do
  let afterDef ← stripPrefixTrim "define " line.trimAscii.toString
  let retPart :: rest := afterDef.splitOn "@" | none
  let fnRaw :: afterOpenList := ("@".intercalate rest).splitOn "(" | none
  let rec takeParams : List Char → Nat → List Char → Option String
    | [], _, _ => none
    | c :: cs, depth, acc =>
      if c == ')' && depth == 0 then some (String.ofList acc.reverse)
      else takeParams cs (if c == '(' then depth + 1 else if c == ')' then depth - 1 else depth) (c :: acc)
  let paramsStr ← takeParams ("(".intercalate afterOpenList).toList 0 []
  let retTy := " ".intercalate ((splitWs (stripHostAttrs retPart)).filter (!linkageQualifiers.contains ·))
  let fnName := fnRaw.trimAscii.toString.replace "\"" ""
  guard (!retTy.isEmpty && !fnName.isEmpty)
  pure (retTy, fnName, (splitTopCommas paramsStr).map cleanParam)

def splitAssign (line : String) : Option String × String :=
  let s := line.trimAscii.toString
  if s.startsWith "%" then
    match s.splitOn "=" with
    | lhs :: rhs :: rest =>
      let l := lhs.trimAscii.toString
      if !l.contains ' ' then (some l, ("=".intercalate (rhs :: rest)).trimAscii.toString) else (none, s)
    | _ => (none, s)
  else (none, s)

def parsePtrOperand (opStr : String) : Option (String × String) := do
  let (pty, ptr) ← splitLastTok opStr
  guard (!pty.isEmpty && (pty == "ptr" || pty.endsWith "*"))
  pure (pty, ptr)

structure GepParsed where
  dst : Option String
  inbounds : Bool
  ty : String
  pty : String
  base : String
  idxs : String
  deriving Repr, BEq

def parseGep (line : String) : Option GepParsed := do
  let (dst, rhs) := splitAssign line
  let after ← stripPrefixTrim "getelementptr " rhs
  let first :: second :: rest := splitTopCommas after | none
  let fToks := splitWs first
  let ty := " ".intercalate (fToks.filter fun t => t != "inbounds" && t != "nuw" && t != "nsw")
  let (pty, base) ← parsePtrOperand second
  guard (!ty.isEmpty)
  pure { dst, inbounds := fToks.contains "inbounds", ty, pty, base, idxs := fmtTail rest }

structure LoadParsed where
  dst : String
  volatile : Bool
  ty : String
  pty : String
  ptr : String
  rest : String
  deriving Repr, BEq

def parseLoad (line : String) : Option LoadParsed := do
  let (some dst, rhs) := splitAssign line | none
  let (vol, afterVol) := stripVolatile (← stripPrefixTrim "load " rhs)
  let tyPart :: ptrPart :: tail := splitTopCommas afterVol | none
  let ty := tyPart.trimAscii.toString
  let (pty, ptr) ← parsePtrOperand ptrPart
  guard (!ty.isEmpty)
  pure { dst, volatile := vol, ty, pty, ptr, rest := fmtTail tail }

structure StoreParsed where
  volatile : Bool
  ty : String
  val : String
  pty : String
  ptr : String
  rest : String
  deriving Repr, BEq

def parseStore (line : String) : Option StoreParsed := do
  let (vol, afterVol) := stripVolatile (← stripPrefixTrim "store " line.trimAscii.toString)
  let valPart :: ptrPart :: tail := splitTopCommas afterVol | none
  let (ty, val) ← splitLastTok valPart
  let (pty, ptr) ← parsePtrOperand ptrPart
  guard (!ty.isEmpty)
  pure { volatile := vol, ty, val, pty, ptr, rest := fmtTail tail }

def parseAlloca (line : String) : Option (String × String) := do
  let (some dst, rhs) := splitAssign line | none
  let after ← stripPrefixTrim "alloca " rhs
  let ty := ((splitTopCommas after).headD "").trimAscii.toString
  guard (!ty.isEmpty)
  pure (dst, ty)

abbrev PtrEnv := List (String × (String × Nat))
def ptrLookup (env : PtrEnv) (k : String) : Option (String × Nat) := (env.find? (·.1 == k)).map (·.2)
def ptrInsert (env : PtrEnv) (k : String) (v : String × Nat) : PtrEnv := (k, v) :: env.filter (·.1 != k)

private def refinePtr (acc : PtrEnv) (ptr ty : String) (defaultAs : Nat) : PtrEnv :=
  match ptrLookup acc ptr with
  | some (et, asp) => if et == "i8" then ptrInsert acc ptr (ty, asp) else acc
  | none => if ptr.startsWith "%" then ptrInsert acc ptr (ty, defaultAs) else acc

def inferPtrPass (defaultAs : Nat) (bodyLines : List String) (env : PtrEnv) : PtrEnv :=
  bodyLines.foldl (fun acc raw =>
    let line := stripMeta raw
    if let some (dst, ty) := parseAlloca line then ptrInsert acc dst (ty, 0)
    else if let some g := parseGep line then
      let bas := ((ptrLookup acc g.base).map (·.2)).getD defaultAs
      let acc1 := refinePtr acc g.base g.ty defaultAs
      match g.dst with | some dst => ptrInsert acc1 dst (g.ty, bas) | none => acc1
    else if let some l := parseLoad line then refinePtr acc l.ptr l.ty defaultAs
    else if let some st := parseStore line then refinePtr acc st.ptr st.ty defaultAs
    else acc) env

def inferPtrTypes (params : List (String × String)) (bodyLines : List String)
    (promoteDeviceAddrspace : Bool) : PtrEnv :=
  let defaultAs := if promoteDeviceAddrspace then 1 else 0
  let seed : PtrEnv := params.foldl (fun acc (ty, nm) =>
    if ty == "ptr" && !nm.isEmpty then ptrInsert acc nm ("i8", defaultAs) else acc) []
  (List.range 4).foldl (fun acc _ => inferPtrPass defaultAs bodyLines acc) seed

def rewriteLine (raw : String) (ptrTypes : PtrEnv) (defaultAs : Nat) : String :=
  let trimmed := (stripMeta raw).trimAscii.toString
  if trimmed.isEmpty then ""
  else if trimmed.endsWith ":" then trimmed
  else
    let line := stripInstFlags trimmed
    if let some g := parseGep line then
      let (et, asp) := (ptrLookup ptrTypes g.base).getD (g.ty, defaultAs)
      let inb := if g.inbounds then "inbounds " else ""
      let lhs := (g.dst.map (s!"{·} = ")).getD ""
      s!"  {lhs}getelementptr {inb}{g.ty}, {typedPtr et asp} {g.base}{g.idxs}"
    else if let some l := parseLoad line then
      let (et, asp) := (ptrLookup ptrTypes l.ptr).getD (l.ty, defaultAs)
      s!"  {l.dst} = load {if l.volatile then "volatile " else ""}{l.ty}, {typedPtr et asp} {l.ptr}{l.rest}"
    else if let some st := parseStore line then
      let (et, asp) := (ptrLookup ptrTypes st.ptr).getD (st.ty, defaultAs)
      s!"  store {if st.volatile then "volatile " else ""}{st.ty} {st.val}, {typedPtr et asp} {st.ptr}{st.rest}"
    else if line.contains "call " then "  " ++ stripHostAttrs line
    else "  " ++ line

def emitKernelMetadata (fns : List NormalizedFunction) : List String :=
  if fns.isEmpty then []
  else
    let header := ["", "!air.kernel = !{" ++ ", ".intercalate ((List.range fns.length).map (s!"!{·}")) ++ "}"]
    let rec go (idx nextId : Nat) (fnNodes argNodes : List String) : List NormalizedFunction → List String
      | [] => header ++ fnNodes.reverse ++ argNodes.reverse
      | fn :: rest =>
        let (argsId, argRefsRev, argNodes1, _) :=
          fn.params.foldl (fun (nid, refsAcc, nodesAcc, (pIdx, bufLoc)) (pty, pname) =>
            let stripped := if pname.startsWith "%" then (pname.drop 1).toString else pname
            let cname := if stripped.isEmpty then s!"arg{pIdx}" else stripped
            if pty.endsWith "*" then
              let node := s!"!{nid} = !\{i32 {pIdx}, !\"air.buffer\", !\"air.location_index\", i32 {bufLoc}, " ++
                s!"i32 1, !\"air.read_write\", !\"air.address_space\", i32 1, !\"air.arg_name\", !\"{cname}\"}"
              (nid + 1, s!"!{nid}" :: refsAcc, node :: nodesAcc, (pIdx + 1, bufLoc + 1))
            else
              (nid + 1, s!"!{nid}" :: refsAcc, s!"!{nid} = !\{i32 {pIdx}, !\"air.arg_name\", !\"{cname}\"}" :: nodesAcc, (pIdx + 1, bufLoc)))
            (nextId, [], argNodes, (0, 0))
        let argsNode := s!"!{argsId} = !\{" ++ ", ".intercalate argRefsRev.reverse ++ "}"
        let fnNode := s!"!{idx} = !\{{fn.retType} ({", ".intercalate (fn.params.map (·.1))})* @{fn.name}, !{argsId}, !{argsId}}"
        go (idx + 1) (argsId + 1) (fnNode :: fnNodes) (argsNode :: argNodes1) rest
    go 0 fns.length [] [] fns

def extractFunctions (lines : List String) :
    List ((String × String × List (String × String)) × List String) :=
  let rec collectBody (bodyRev : List String) : List String → List String × List String
    | [] => (bodyRev.reverse, [])
    | l :: rest => if l.trimAscii.toString == "}" then (bodyRev.reverse, rest) else collectBody (l :: bodyRev) rest
  let rec go (fuel : Nat) (ls : List String)
      (acc : List ((String × String × List (String × String)) × List String)) :=
    match fuel, ls with
    | 0, _ | _, [] => acc.reverse
    | fuel + 1, l :: rest =>
      if shouldSkipLine l then go fuel rest acc
      else match parseDefineHeader l with
        | some hdr => let (body, after) := collectBody [] rest; go fuel after ((hdr, body) :: acc)
        | none => go fuel rest acc
  go (lines.length + 1) lines []

def normalizeCpuIr (irText : String) (promoteDeviceAddrspace : Bool := true)
    (emitKernelMetadataFlag : Bool := true) : NormalizedModule :=
  let defaultAs := if promoteDeviceAddrspace then 1 else 0
  let normFns := (extractFunctions (irText.splitOn "\n")).map fun ((retTy, fnName, parsedParams), body) =>
    let ptys := inferPtrTypes parsedParams body promoteDeviceAddrspace
    let tparams := parsedParams.map fun (ty, nm) =>
      if ty == "ptr" then let (et, asp) := (ptrLookup ptys nm).getD ("i8", defaultAs); (typedPtr et asp, nm)
      else (ty, nm)
    let paramSig := ", ".intercalate (tparams.map fun (ty, nm) => (if nm.isEmpty then ty else s!"{ty} {nm}").trimAscii.toString)
    let needsEntry := ((body.map (·.trimAscii.toString)).find? (!·.isEmpty)).any (!·.endsWith ":")
    let bodyRewritten := (body.map (rewriteLine · ptys defaultAs)).filter (!·.isEmpty)
    let fnLines := [s!"define {retTy} @{fnName}({paramSig}) \{"] ++ (if needsEntry then ["entry:"] else []) ++ bodyRewritten ++ ["}"]
    { name := fnName, retType := retTy, params := tparams, irText := "\n".intercalate fnLines : NormalizedFunction }
  let bodyBlock := if normFns.isEmpty then [] else ["\n\n".intercalate (normFns.map (·.irText))]
  let metaLines := if emitKernelMetadataFlag && !normFns.isEmpty then emitKernelMetadata normFns else []
  let fullText := "\n".intercalate (bodyBlock ++ metaLines) ++ "\n"
  let (valid, parseError) := match AIRLean.IR.Parse.parseModule fullText.toUTF8 with
    | .ok _ => (true, none) | .error e => (false, some s!"line {e.line}: {e.msg}")
  { irText := fullText, functions := normFns, valid, parseError }

def NormalizedFunction.toJson (fn : NormalizedFunction) : Json :=
  Json.mkObj [("name", .str fn.name), ("ret_type", .str fn.retType),
    ("params", .arr (fn.params.map fun (ty, nm) => .arr #[.str ty, .str nm]).toArray), ("ir_text", .str fn.irText)]

def NormalizedModule.toJson (m : NormalizedModule) : Json :=
  Json.mkObj [("ir_text", .str m.irText), ("valid", .bool m.valid),
    ("parse_error", jOptStr m.parseError), ("functions", .arr (m.functions.map NormalizedFunction.toJson).toArray)]

end AIRLean.IR.CpuIrNorm
