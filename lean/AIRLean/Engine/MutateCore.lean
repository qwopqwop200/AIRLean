import AIRLean.Engine.InitGen

/-!
# Pure Lean 4 Kernel/AIR Mutant Generator & Strict Mutant-Kill Classifier (`AIRLean.Engine.MutateCore`)
-/

namespace AIRLean.Engine.MutateCore

open AIRLean.Engine.InitGen (hasSubstr)

inductive MutantKind where
  | removeBarrier | flipLtToLe | offsetShift | flipNuwNsw
  | flipFaddToFsub | flipFsubToFadd | flipFmulToFadd
  | flipAddToSub | flipSubToAdd | flipMulToAdd
  | zeroStoreValue | removeGuard
  deriving Repr, DecidableEq, BEq, Inhabited

private def kindTable : List (MutantKind × String) :=
  [(.removeBarrier, "remove-barrier"), (.flipLtToLe, "flip-lt-to-le"), (.offsetShift, "off-by-one-gep"),
   (.flipNuwNsw, "flip-nuw-nsw"), (.flipFaddToFsub, "flip-fadd-to-fsub"), (.flipFsubToFadd, "flip-fsub-to-fadd"),
   (.flipFmulToFadd, "flip-fmul-to-fadd"), (.flipAddToSub, "flip-add-to-sub"), (.flipSubToAdd, "flip-sub-to-add"),
   (.flipMulToAdd, "flip-mul-to-add"), (.zeroStoreValue, "zero-store-value"), (.removeGuard, "remove-guard")]

def MutantKind.toString (k : MutantKind) : String := (kindTable.lookup k).getD "unknown"

instance : ToString MutantKind := ⟨MutantKind.toString⟩

def kindOrder : List MutantKind := kindTable.map (·.1)

structure Mutant where
  name : String
  kind : MutantKind
  line : Nat
  source : String
  deriving Repr, DecidableEq, BEq, Inhabited

inductive EvalStatus where
  | proved | refuted | counterexample | buildError | syntaxError | parseError | timeout | unknown
  deriving Repr, DecidableEq, BEq, Inhabited

def EvalStatus.ofString (s : String) : EvalStatus :=
  match s.trimAscii.toString.toLower with
  | "proved" | "verified" | "ok" => .proved
  | "refuted" | "unsat_spec" | "falsified" => .refuted
  | "counterexample" | "concrete_fail" | "failed" | "confirmed" | "definite" => .counterexample
  | "build_error" | "compile_error" | "builderror" => .buildError
  | "syntax_error" | "syntaxerror" => .syntaxError
  | "parse_error" | "parseerror" | "invalid" => .parseError
  | "timeout" => .timeout
  | _ => .unknown

structure MutantEvalInput where
  status : EvalStatus
  hasBuildError : Bool := false
  hasSyntaxError : Bool := false
  hasCounterexample : Bool := false
  hasProofRefutation : Bool := false
  reason : String := ""
  deriving Repr, DecidableEq, BEq, Inhabited

inductive MutantClass where
  | killed_proof | killed_concrete | survived | invalid_mutant
  deriving Repr, DecidableEq, BEq, Inhabited

def MutantClass.toString : MutantClass → String
  | .killed_proof => "killed_proof" | .killed_concrete => "killed_concrete"
  | .survived => "survived" | .invalid_mutant => "invalid_mutant"

instance : ToString MutantClass := ⟨MutantClass.toString⟩

def MutantClass.isKilled : MutantClass → Bool
  | .killed_proof | .killed_concrete => true
  | _ => false

/-- Strict mutant-kill classifier: build/syntax/parse errors always map to `invalid_mutant`. -/
def classifyMutant (inp : MutantEvalInput) : MutantClass :=
  if inp.hasBuildError || inp.hasSyntaxError ||
     decide (inp.status = .buildError) || decide (inp.status = .syntaxError) || decide (inp.status = .parseError) then
    .invalid_mutant
  else if decide (inp.status = .refuted) || inp.hasProofRefutation then .killed_proof
  else if decide (inp.status = .counterexample) || inp.hasCounterexample then .killed_concrete
  else .survived

/-! ## Pure line-level string helpers -/

private def replaceFirst (s needle repl : String) : Option String :=
  if needle.isEmpty then none
  else match s.splitOn needle with
    | [] | [_] => none
    | before :: rest => some (before ++ repl ++ String.intercalate needle rest)

private def leadingSpaces (s : String) : String :=
  String.ofList (s.toList.takeWhile fun c => c == ' ' || c == '\t')

private def splitLinesKeepInfo (text : String) : List String × Bool :=
  let trailingNl := text.endsWith "\n"
  let raw := text.splitOn "\n"
  let cleaned := if trailingNl then match raw.reverse with | "" :: rest => rest.reverse | _ => raw else raw
  (cleaned.map fun s => if s.endsWith "\r" then (s.dropEnd 1).toString else s, trailingNl)

private def joinLines (lines : List String) (trailingNl : Bool) : String :=
  let body := String.intercalate "\n" lines
  if trailingNl then body ++ "\n" else body

private def replaceLineAt (lines : List String) (idx : Nat) (newLines : List String) : List String :=
  lines.take idx ++ newLines ++ lines.drop (idx + 1)

private def defineFnName? (line : String) : Option String :=
  let trimmed := line.trimAsciiStart.toString
  if !trimmed.startsWith "define " then none
  else match trimmed.splitOn "@" with
    | _ :: afterAt :: _ =>
      let nameChars := match afterAt.toList with
        | '"' :: rest => rest.takeWhile (· != '"')
        | cs => cs.takeWhile fun c => c.isAlphanum || c == '_' || c == '$' || c == '.'
      if nameChars.isEmpty then none else some (String.ofList nameChars)
    | _ => none

def targetLineIndices (lines : List String) (kernel : Option String) : List Nat :=
  if !lines.any fun l => (defineFnName? l).isSome then List.range lines.length
  else
    let rec go (xs : List String) (idx : Nat) (inBody matchedFn : Bool) (acc : List Nat) : List Nat :=
      match xs with
      | [] => acc.reverse
      | line :: rest =>
        if !inBody then
          match defineFnName? line with
          | some fnName => go rest (idx + 1) (line.contains '{') (kernel.all (fnName == ·)) acc
          | none => go rest (idx + 1) false false acc
        else if line.trimAscii.toString == "}" then go rest (idx + 1) false false acc
        else go rest (idx + 1) true matchedFn (if matchedFn then idx :: acc else acc)
    go lines 0 false false []

private def replaceStrictLtMsl (s : String) : Option String :=
  let trimmed := s.trimAsciiStart.toString
  if trimmed.startsWith "#" || trimmed.startsWith "//" || trimmed.startsWith ";" then none
  else
    let rec go : List Char → Option Char → List Char → Option String
      | [], _, _ => none
      | '<' :: rest, prev, acc =>
        if prev == some ' ' && rest.head? == some ' ' then some (String.ofList (acc.reverse ++ ['<', '='] ++ rest))
        else go rest (some '<') ('<' :: acc)
      | c :: rest, _, acc => go rest (some c) (c :: acc)
    go s.toList none []

private def mutateAirStore (line : String) : Option String :=
  if !line.trimAsciiStart.toString.startsWith "store " then none
  else match line.splitOn "," with
    | lhs :: rest =>
      match ((lhs.splitOn " ").filter (!·.isEmpty)).reverse with
      | val :: ty :: revPrefix =>
        let newVal? :=
          if ["i8", "i16", "i32", "i64"].contains ty then some (if val == "0" then "1" else "0")
          else if ["half", "bfloat", "float", "double"].contains ty then
            some (if val == "0.0" || val == "0.000000e+00" || val == "-0.0" then "1.000000e+00" else "0.000000e+00")
          else none
        newVal?.map fun nv =>
          String.intercalate "," ((leadingSpaces line ++ String.intercalate " " (revPrefix.reverse ++ [ty, nv])) :: rest)
      | _ => none
    | [] => none

private def mutateOffsetShift (line : String) (gepCounter : Nat) : Option (List String × Nat) :=
  if hasSubstr line "= getelementptr " then
    match (line.splitOn ",").reverse with
    | lastPart :: revInit =>
      match (lastPart.trimAscii.toString.splitOn " ").filter (!·.isEmpty) with
      | idxTy :: idxVal :: extra =>
        if idxTy == "i32" || idxTy == "i64" then
          let pfx := String.intercalate "," revInit.reverse
          let suf := if extra.isEmpty then "" else " " ++ String.intercalate " " extra
          if idxVal.startsWith "%" then
            let tmp := s!"%airlean_mut_gep_{gepCounter}"
            some ([s!"{leadingSpaces line}{tmp} = add {idxTy} {idxVal}, 1", s!"{pfx}, {idxTy} {tmp}{suf}"], gepCounter + 1)
          else idxVal.toNat?.map fun n => ([s!"{pfx}, {idxTy} {n + 1}{suf}"], gepCounter)
        else none
      | _ => none
    | [] => none
  else match line.splitOn "[" with
    | pre :: inside :: rest =>
      match inside.splitOn "]" with
      | idxExpr :: afterBracket =>
        let idxTrim := idxExpr.trimAscii.toString
        if idxTrim.isEmpty || hasSubstr idxTrim "buffer(" || hasSubstr idxTrim "thread_" then none
        else some ([String.intercalate "[" (pre :: String.intercalate "]" ((idxTrim ++ " + 1") :: afterBracket) :: rest)], gepCounter)
      | [] => none
    | _ => none

private def firstReplace (line : String) (rules : List (String × String × MutantKind)) :
    Option (MutantKind × List String) :=
  rules.findSome? fun (needle, repl, k) => (replaceFirst line needle repl).map fun r => (k, [r])

private def ltRules : List (String × String × MutantKind) :=
  [("icmp slt ", "icmp sle ", .flipLtToLe), ("icmp ult ", "icmp ule ", .flipLtToLe), ("fcmp olt ", "fcmp ole ", .flipLtToLe)]

private def nuwRules : List (String × String × MutantKind) :=
  [(" nuw nsw ", " ", .flipNuwNsw), (" nsw ", " nuw ", .flipNuwNsw), (" nuw ", " nsw ", .flipNuwNsw)]

private def arithRules : List (String × String × MutantKind) :=
  [("= fadd ", "= fsub ", .flipFaddToFsub), ("= fsub ", "= fadd ", .flipFsubToFadd), ("= fmul ", "= fadd ", .flipFmulToFadd),
   ("= add ", "= sub ", .flipAddToSub), ("= sub ", "= add ", .flipSubToAdd), ("= mul ", "= add ", .flipMulToAdd)]

private def mutateSingleLine (line : String) (gepCounter : Nat) : List (MutantKind × List String) × Nat :=
  let trimmed := line.trimAsciiStart.toString
  let indent := leadingSpaces line
  if trimmed.isEmpty || trimmed.startsWith ";" || trimmed.startsWith "//" then ([], gepCounter)
  else
    let cBarrier :=
      if hasSubstr trimmed "threadgroup_barrier(" then some (.removeBarrier, [indent ++ "// removed barrier"])
      else if hasSubstr trimmed "@air.wg.barrier" || hasSubstr trimmed "@llvm.air.wg.barrier" then
        some (.removeBarrier, [indent ++ "; removed barrier"])
      else none
    let cLt := firstReplace line ltRules <|> (replaceStrictLtMsl line).map (.flipLtToLe, [·])
    let cNuw := firstReplace line nuwRules
    let cArith := firstReplace line arithRules
    let cStore := (mutateAirStore line).map (.zeroStoreValue, [·])
    let cGuard :=
      if trimmed.startsWith "if (" && hasSubstr trimmed "return" then some (.removeGuard, [indent ++ "// removed guard"])
      else if trimmed.startsWith "br i1 " then
        match line.splitOn ", label " with | _ :: _ :: lbl2 :: _ => some (.removeGuard, [indent ++ "br label " ++ lbl2]) | _ => none
      else none
    let base := [cBarrier, cLt, cNuw, cArith, cStore, cGuard].filterMap id
    match mutateOffsetShift line gepCounter with
    | some (repLines, nextCounter) => (base ++ [(.offsetShift, repLines)], nextCounter)
    | none => (base, gepCounter)

private def interleaveBuckets (buckets : List (MutantKind × List (Nat × String))) (fuel : Nat) : List Mutant :=
  let rec go : Nat → Nat → List Mutant → List Mutant
    | 0, _, acc => acc.reverse
    | rem' + 1, roundIdx, acc =>
      let (added, acc') := buckets.foldl (fun (flag, out) (kind, items) =>
        match items[roundIdx]? with
        | some (lineNo, src) =>
          let label := if roundIdx == 0 then kind.toString else s!"{kind.toString}#{roundIdx + 1}"
          (true, { name := label, kind, line := lineNo, source := src } :: out)
        | none => (flag, out)) (false, acc)
      if !added then acc'.reverse else go rem' (roundIdx + 1) acc'
  go fuel 0 []

def generateMutants (airOrMsl : String) (kernel : Option String := none)
    (maxMutants : Option Nat := none) : List Mutant :=
  if airOrMsl.isEmpty then []
  else
    let (lines, trailingNl) := splitLinesKeepInfo airOrMsl
    let rec collect (idxs : List Nat) (gepCounter : Nat) (raw : List (MutantKind × Nat × String)) :
        List (MutantKind × Nat × String) :=
      match idxs with
      | [] => raw.reverse
      | idx :: rest =>
        match lines[idx]? with
        | none => collect rest gepCounter raw
        | some line =>
          let (cands, nextGep) := mutateSingleLine line gepCounter
          let added := cands.filterMap fun (k, repLines) =>
            let mutated := joinLines (replaceLineAt lines idx repLines) trailingNl
            if mutated == airOrMsl then none else some (k, idx + 1, mutated)
          collect rest nextGep (added.reverse ++ raw)
    let rawAll := collect (targetLineIndices lines kernel) 0 []
    let buckets := kindOrder.filterMap fun k =>
      let items := rawAll.filterMap fun (mk, ln, src) => if mk == k then some (ln, src) else none
      if items.isEmpty then none else some (k, items)
    let all := interleaveBuckets buckets (rawAll.length + 1)
    match maxMutants with | some cap => all.take cap | none => all

/-! ## Headline Theorems -/

theorem classifyMutant_buildError_never_killed (inp : MutantEvalInput)
    (h : inp.hasBuildError = true ∨ inp.status = .buildError) :
    classifyMutant inp = .invalid_mutant ∧ (classifyMutant inp).isKilled = false := by
  unfold classifyMutant; rcases h with h | h <;> simp [h, MutantClass.isKilled]

theorem classifyMutant_refuted_is_killed (inp : MutantEvalInput)
    (hnoBuild : inp.hasBuildError = false) (hnoSyntax : inp.hasSyntaxError = false)
    (href : inp.status = .refuted) :
    classifyMutant inp = .killed_proof ∧ (classifyMutant inp).isKilled = true := by
  simp [classifyMutant, hnoBuild, hnoSyntax, href, MutantClass.isKilled]

theorem generateMutants_deterministic (src1 src2 : String) (k1 k2 : Option String)
    (m1 m2 : Option Nat) (hs : src1 = src2) (hk : k1 = k2) (hm : m1 = m2) :
    generateMutants src1 k1 m1 = generateMutants src2 k2 m2 := by
  subst hs; subst hk; subst hm; rfl

end AIRLean.Engine.MutateCore
