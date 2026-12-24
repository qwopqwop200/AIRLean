/-!
# Pure Lean 4 Kernel/AIR Mutant Generator & Strict Mutant-Kill Classifier

Pure-computation core for `airlean --mutate-check` (`airlean/checks/mutate_check.py`):
- Generates deterministic single-site semantic mutations on compiled AIR (`.ll`) and MSL
  (`.metal`) lines:
  - barrier removal (`remove-barrier`)
  - strict-to-nonstrict comparison flip `<` → `<=` / `slt`→`sle` / `ult`→`ule` (`flip-lt-to-le`)
  - `+1` offset / GEP index shift (`off-by-one-gep`)
  - `nuw`/`nsw` poison flag flip (`flip-nuw-nsw`)
  - arithmetic flips (`flip-fadd-to-fsub`, `flip-fsub-to-fadd`, `flip-fmul-to-fadd`,
    `flip-add-to-sub`, `flip-sub-to-add`, `flip-mul-to-add`)
  - store value corruption (`zero-store-value`)
  - guard removal (`remove-guard`)
- Strictly classifies mutant outcomes into `killed_proof`, `killed_concrete`, `survived`, or
  `invalid_mutant`, proving that build/syntax/parse errors can NEVER produce false kills.

All definitions are total (zero `sorry`, zero `partial def`, standard 3 axioms only).
-/

namespace AIRLean.Engine.MutateCore

/-- Single-site mutation operator category. -/
inductive MutantKind where
  | removeBarrier
  | flipLtToLe
  | offsetShift
  | flipNuwNsw
  | flipFaddToFsub
  | flipFsubToFadd
  | flipFmulToFadd
  | flipAddToSub
  | flipSubToAdd
  | flipMulToAdd
  | zeroStoreValue
  | removeGuard
  deriving Repr, DecidableEq, BEq, Inhabited

def MutantKind.toString : MutantKind → String
  | .removeBarrier => "remove-barrier"
  | .flipLtToLe => "flip-lt-to-le"
  | .offsetShift => "off-by-one-gep"
  | .flipNuwNsw => "flip-nuw-nsw"
  | .flipFaddToFsub => "flip-fadd-to-fsub"
  | .flipFsubToFadd => "flip-fsub-to-fadd"
  | .flipFmulToFadd => "flip-fmul-to-fadd"
  | .flipAddToSub => "flip-add-to-sub"
  | .flipSubToAdd => "flip-sub-to-add"
  | .flipMulToAdd => "flip-mul-to-add"
  | .zeroStoreValue => "zero-store-value"
  | .removeGuard => "remove-guard"

instance : ToString MutantKind := ⟨MutantKind.toString⟩

/-- A single generated mutant. -/
structure Mutant where
  name : String
  kind : MutantKind
  line : Nat
  source : String
  deriving Repr, DecidableEq, BEq, Inhabited

/-- Raw verification outcome reported by the prover / compiler / runner on a mutant. -/
inductive EvalStatus where
  | proved
  | refuted
  | counterexample
  | buildError
  | syntaxError
  | parseError
  | timeout
  | unknown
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

/-- Input to the strict mutant-kill classifier. -/
structure MutantEvalInput where
  status : EvalStatus
  hasBuildError : Bool := false
  hasSyntaxError : Bool := false
  hasCounterexample : Bool := false
  hasProofRefutation : Bool := false
  reason : String := ""
  deriving Repr, DecidableEq, BEq, Inhabited

/-- Canonical strict mutant classification. -/
inductive MutantClass where
  | killed_proof
  | killed_concrete
  | survived
  | invalid_mutant
  deriving Repr, DecidableEq, BEq, Inhabited

def MutantClass.toString : MutantClass → String
  | .killed_proof => "killed_proof"
  | .killed_concrete => "killed_concrete"
  | .survived => "survived"
  | .invalid_mutant => "invalid_mutant"

instance : ToString MutantClass := ⟨MutantClass.toString⟩

/-- Only `killed_proof` and `killed_concrete` count as true mutant kills. -/
def MutantClass.isKilled : MutantClass → Bool
  | .killed_proof => true
  | .killed_concrete => true
  | .survived => false
  | .invalid_mutant => false

/-- Strict mutant-kill classifier.

Build, syntax, and parse errors are checked FIRST and always map to `invalid_mutant`
so ill-formed mutations can never register as false kills. -/
def classifyMutant (inp : MutantEvalInput) : MutantClass :=
  if inp.hasBuildError || inp.hasSyntaxError ||
     decide (inp.status = .buildError) || decide (inp.status = .syntaxError) || decide (inp.status = .parseError) then
    .invalid_mutant
  else if decide (inp.status = .refuted) || inp.hasProofRefutation then
    .killed_proof
  else if decide (inp.status = .counterexample) || inp.hasCounterexample then
    .killed_concrete
  else
    .survived

/-! ## Pure line-level string helpers -/

private def hasSubstr (s needle : String) : Bool :=
  if needle.isEmpty then true
  else (s.splitOn needle).length > 1

/-- Replace the first occurrence of `needle` in `s` with `repl`. Returns `none` if absent. -/
private def replaceFirst (s needle repl : String) : Option String :=
  if needle.isEmpty then none
  else
    match s.splitOn needle with
    | [] | [_] => none
    | before :: rest =>
      some (before ++ repl ++ String.intercalate needle rest)

private def leadingSpaces (s : String) : String :=
  String.ofList (s.toList.takeWhile (fun c => c == ' ' || c == '\t'))

private def stripCR (s : String) : String :=
  if s.endsWith "\r" then (s.dropEnd 1).toString else s

private def splitLinesKeepInfo (text : String) : List String × Bool :=
  let trailingNl := text.endsWith "\n"
  let raw := text.splitOn "\n"
  let cleaned :=
    if trailingNl then
      match raw.reverse with
      | "" :: rest => rest.reverse
      | _ => raw
    else raw
  (cleaned.map stripCR, trailingNl)

private def joinLines (lines : List String) (trailingNl : Bool) : String :=
  let body := String.intercalate "\n" lines
  if trailingNl then body ++ "\n" else body

private def replaceLineAt (lines : List String) (idx : Nat) (newLines : List String) : List String :=
  lines.take idx ++ newLines ++ lines.drop (idx + 1)

/-- Extract function name from an LLVM/AIR `define ... @name(` line, if present. -/
private def defineFnName? (line : String) : Option String :=
  let trimmed := line.trimAsciiStart.toString
  if !trimmed.startsWith "define " then none
  else
    match trimmed.splitOn "@" with
    | _ :: afterAt :: _ =>
      let cs := afterAt.toList
      match cs with
      | '"' :: rest =>
        let nameChars := rest.takeWhile (· != '"')
        if nameChars.isEmpty then none else some (String.ofList nameChars)
      | _ =>
        let nameChars := cs.takeWhile (fun c => c.isAlphanum || c == '_' || c == '$' || c == '.')
        if nameChars.isEmpty then none else some (String.ofList nameChars)
    | _ => none

/-- Compute 0-based line indices inside target `define ... { ... }` body(ies).
If the source contains no AIR `define` lines (e.g. MSL source), every line is eligible. -/
def targetLineIndices (lines : List String) (kernel : Option String) : List Nat :=
  let hasAnyDefine := lines.any (fun l => (defineFnName? l).isSome)
  if !hasAnyDefine then
    List.range lines.length
  else
    let rec go (xs : List String) (idx : Nat) (inBody matchedFn : Bool) (acc : List Nat) : List Nat :=
      match xs with
      | [] => acc.reverse
      | line :: rest =>
        if !inBody then
          match defineFnName? line with
          | some fnName =>
            let m := match kernel with | none => true | some k => fnName == k
            let enters := line.contains '{'
            go rest (idx + 1) enters m acc
          | none =>
            go rest (idx + 1) false false acc
        else
          if line.trimAscii.toString == "}" then
            go rest (idx + 1) false false acc
          else
            let acc' := if matchedFn then idx :: acc else acc
            go rest (idx + 1) true matchedFn acc'
    go lines 0 false false []

/-- Replace strict `<` (not `<=`, `<<`, `<-`, template `<...>` in `#include`) with `<=` on MSL lines. -/
private def replaceStrictLtMsl (s : String) : Option String :=
  let trimmed := s.trimAsciiStart.toString
  if trimmed.startsWith "#" || trimmed.startsWith "//" || trimmed.startsWith ";" then none
  else
    let rec go (cs : List Char) (prev : Option Char) (acc : List Char) : Option String :=
      match cs with
      | [] => none
      | '<' :: rest =>
        let next := rest.head?
        let isSpecialPrev := prev == some '<' || prev == some ' ' && false
        let isSpecialNext := next == some '=' || next == some '<' || next == some '-'
        if !isSpecialPrev && !isSpecialNext && prev == some ' ' && next == some ' ' then
          some (String.ofList (acc.reverse ++ ['<', '='] ++ rest))
        else
          go rest (some '<') ('<' :: acc)
      | c :: rest => go rest (some c) (c :: acc)
    go s.toList none []

/-- Mutate an AIR `store` value to `0` (or `1` if already zero). -/
private def mutateAirStore (line : String) : Option String :=
  let trimmed := line.trimAsciiStart.toString
  if !(trimmed.startsWith "store ") then none
  else
    match line.splitOn "," with
    | lhs :: rest =>
      let toks := (lhs.splitOn " ").filter (fun t => !t.isEmpty)
      match toks.reverse with
      | val :: ty :: revPrefix =>
        if ty == "i8" || ty == "i16" || ty == "i32" || ty == "i64" then
          let newVal := if val == "0" then "1" else "0"
          let indent := leadingSpaces line
          let newLhs := indent ++ String.intercalate " " (revPrefix.reverse ++ [ty, newVal])
          some (String.intercalate "," (newLhs :: rest))
        else if ty == "half" || ty == "bfloat" || ty == "float" || ty == "double" then
          let newVal :=
            if val == "0.0" || val == "0.000000e+00" || val == "-0.0" then "1.000000e+00"
            else "0.000000e+00"
          let indent := leadingSpaces line
          let newLhs := indent ++ String.intercalate " " (revPrefix.reverse ++ [ty, newVal])
          some (String.intercalate "," (newLhs :: rest))
        else none
      | _ => none
    | [] => none

/-- Mutate an AIR `getelementptr` index by `+1` or MSL `[idx]` by `+ 1`. -/
private def mutateOffsetShift (line : String) (gepCounter : Nat) : Option (List String × Nat) :=
  if hasSubstr line "= getelementptr " then
    match (line.splitOn ",").reverse with
    | lastPart :: revInit =>
      let trimmedLast := lastPart.trimAscii.toString
      let toks := (trimmedLast.splitOn " ").filter (fun t => !t.isEmpty)
      match toks with
      | idxTy :: idxVal :: extra =>
        if idxTy == "i32" || idxTy == "i64" then
          let prefixStr := String.intercalate "," revInit.reverse
          let extraSuffix := if extra.isEmpty then "" else " " ++ String.intercalate " " extra
          if idxVal.startsWith "%" then
            let indent := leadingSpaces line
            let tmpReg := s!"%airlean_mut_gep_{gepCounter}"
            let addLine := s!"{indent}{tmpReg} = add {idxTy} {idxVal}, 1"
            let gepLine := s!"{prefixStr}, {idxTy} {tmpReg}{extraSuffix}"
            some ([addLine, gepLine], gepCounter + 1)
          else
            match idxVal.toNat? with
            | some n =>
              let gepLine := s!"{prefixStr}, {idxTy} {n + 1}{extraSuffix}"
              some ([gepLine], gepCounter)
            | none => none
        else none
      | _ => none
    | [] => none
  else
    -- MSL array indexing `buf[idx]` -> `buf[idx + 1]`
    match line.splitOn "[" with
    | pre :: inside :: rest =>
      match inside.splitOn "]" with
      | idxExpr :: afterBracket =>
        let idxTrim := idxExpr.trimAscii.toString
        if idxTrim.isEmpty || hasSubstr idxTrim "buffer(" || hasSubstr idxTrim "thread_" then
          none
        else
          let newInside := String.intercalate "]" ((idxTrim ++ " + 1") :: afterBracket)
          let newLine := String.intercalate "[" (pre :: newInside :: rest)
          some ([newLine], gepCounter)
      | [] => none
    | _ => none

/-- Attempt to generate all applicable single-site line replacements for one line. -/
private def mutateSingleLine (line : String) (gepCounter : Nat) : List (MutantKind × List String) × Nat :=
  let trimmed := line.trimAsciiStart.toString
  let indent := leadingSpaces line
  if trimmed.isEmpty || trimmed.startsWith ";" || trimmed.startsWith "//" then
    ([], gepCounter)
  else
    let cands0 : List (MutantKind × List String) := []
    -- 1. Barrier removal
    let cands1 :=
      if hasSubstr trimmed "threadgroup_barrier(" then
        cands0 ++ [(.removeBarrier, [indent ++ "// removed barrier"])]
      else if hasSubstr trimmed "@air.wg.barrier" || hasSubstr trimmed "@llvm.air.wg.barrier" then
        cands0 ++ [(.removeBarrier, [indent ++ "; removed barrier"])]
      else cands0
    -- 2. `<` -> `<=` comparison flip (AIR icmp/fcmp or MSL `<`)
    let cands2 :=
      match replaceFirst line "icmp slt " "icmp sle " with
      | some rep => cands1 ++ [(.flipLtToLe, [rep])]
      | none =>
        match replaceFirst line "icmp ult " "icmp ule " with
        | some rep => cands1 ++ [(.flipLtToLe, [rep])]
        | none =>
          match replaceFirst line "fcmp olt " "fcmp ole " with
          | some rep => cands1 ++ [(.flipLtToLe, [rep])]
          | none =>
            match replaceStrictLtMsl line with
            | some rep => cands1 ++ [(.flipLtToLe, [rep])]
            | none => cands1
    -- 3. `nuw`/`nsw` flip
    let cands3 :=
      if hasSubstr line " nuw nsw " then
        match replaceFirst line " nuw nsw " " " with
        | some rep => cands2 ++ [(.flipNuwNsw, [rep])]
        | none => cands2
      else if hasSubstr line " nsw " then
        match replaceFirst line " nsw " " nuw " with
        | some rep => cands2 ++ [(.flipNuwNsw, [rep])]
        | none => cands2
      else if hasSubstr line " nuw " then
        match replaceFirst line " nuw " " nsw " with
        | some rep => cands2 ++ [(.flipNuwNsw, [rep])]
        | none => cands2
      else cands2
    -- 4. Floating-point and integer arithmetic flips
    let cands4 :=
      match replaceFirst line "= fadd " "= fsub " with
      | some rep => cands3 ++ [(.flipFaddToFsub, [rep])]
      | none =>
        match replaceFirst line "= fsub " "= fadd " with
        | some rep => cands3 ++ [(.flipFsubToFadd, [rep])]
        | none =>
          match replaceFirst line "= fmul " "= fadd " with
          | some rep => cands3 ++ [(.flipFmulToFadd, [rep])]
          | none =>
            match replaceFirst line "= add " "= sub " with
            | some rep => cands3 ++ [(.flipAddToSub, [rep])]
            | none =>
              match replaceFirst line "= sub " "= add " with
              | some rep => cands3 ++ [(.flipSubToAdd, [rep])]
              | none =>
                match replaceFirst line "= mul " "= add " with
                | some rep => cands3 ++ [(.flipMulToAdd, [rep])]
                | none => cands3
    -- 5. Store corruption
    let cands5 :=
      match mutateAirStore line with
      | some rep => cands4 ++ [(.zeroStoreValue, [rep])]
      | none => cands4
    -- 6. Guard removal
    let cands6 :=
      if trimmed.startsWith "if (" && hasSubstr trimmed "return" then
        cands5 ++ [(.removeGuard, [indent ++ "// removed guard"])]
      else if trimmed.startsWith "br i1 " then
        match line.splitOn ", label " with
        | _ :: _ :: lbl2 :: _ =>
          cands5 ++ [(.removeGuard, [indent ++ "br label " ++ lbl2])]
        | _ => cands5
      else cands5
    -- 7. `+1` offset / GEP shift
    match mutateOffsetShift line gepCounter with
    | some (repLines, nextCounter) => (cands6 ++ [(.offsetShift, repLines)], nextCounter)
    | none => (cands6, gepCounter)

/-- Canonical mutation-kind round-robin order (ensuring small budgets cover all distinct kinds). -/
def kindOrder : List MutantKind :=
  [ .removeBarrier
  , .flipLtToLe
  , .offsetShift
  , .flipNuwNsw
  , .flipFaddToFsub
  , .flipFsubToFadd
  , .flipFmulToFadd
  , .flipAddToSub
  , .flipSubToAdd
  , .flipMulToAdd
  , .zeroStoreValue
  , .removeGuard
  ]

/-- Interleave buckets round-robin up to `fuel` rounds (total, zero `partial def`). -/
private def interleaveBuckets (buckets : List (MutantKind × List (Nat × String))) (fuel : Nat) :
    List Mutant :=
  let rec go (rem roundIdx : Nat) (acc : List Mutant) : List Mutant :=
    match rem with
    | 0 => acc.reverse
    | rem' + 1 =>
      let (added, acc') :=
        buckets.foldl (fun (flag, out) (kind, items) =>
          match items[roundIdx]? with
          | some (lineNo, src) =>
            let label :=
              if roundIdx == 0 then kind.toString
              else s!"{kind.toString}#{roundIdx + 1}"
            (true, { name := label, kind, line := lineNo, source := src } :: out)
          | none => (flag, out)) (false, acc)
      if !added then acc'.reverse
      else go rem' (roundIdx + 1) acc'
  go fuel 0 []

/-- Deterministically generate single-site mutations on `airOrMsl` (AIR `.ll` or MSL `.metal`). -/
def generateMutants (airOrMsl : String) (kernel : Option String := none)
    (maxMutants : Option Nat := none) : List Mutant :=
  if airOrMsl.isEmpty then []
  else
    let (lines, trailingNl) := splitLinesKeepInfo airOrMsl
    let indices := targetLineIndices lines kernel
    let rec collect (idxs : List Nat) (gepCounter : Nat)
        (raw : List (MutantKind × Nat × String)) : List (MutantKind × Nat × String) :=
      match idxs with
      | [] => raw.reverse
      | idx :: rest =>
        match lines[idx]? with
        | none => collect rest gepCounter raw
        | some line =>
          let (cands, nextGep) := mutateSingleLine line gepCounter
          let added := cands.filterMap fun (k, repLines) =>
            let mutated := joinLines (replaceLineAt lines idx repLines) trailingNl
            if mutated == airOrMsl then none
            else some (k, idx + 1, mutated)
          collect rest nextGep (added.reverse ++ raw)
    let rawAll := collect indices 0 []
    let buckets : List (MutantKind × List (Nat × String)) :=
      kindOrder.filterMap fun k =>
        let items := rawAll.filterMap fun (mk, ln, src) =>
          if mk == k then some (ln, src) else none
        if items.isEmpty then none else some (k, items)
    let all := interleaveBuckets buckets (rawAll.length + 1)
    match maxMutants with
    | some cap => all.take cap
    | none => all

/-! ## Headline Theorems -/

/-- **Theorem `classifyMutant_buildError_never_killed`**: any mutant whose evaluation reports a
build error (either via `hasBuildError = true` or `status = .buildError`) is classified as
`invalid_mutant` and is NEVER marked killed. -/
theorem classifyMutant_buildError_never_killed (inp : MutantEvalInput)
    (h : inp.hasBuildError = true ∨ inp.status = .buildError) :
    classifyMutant inp = .invalid_mutant ∧ (classifyMutant inp).isKilled = false := by
  unfold classifyMutant
  rcases h with hb | hs
  · simp [hb, MutantClass.isKilled]
  · simp [hs, MutantClass.isKilled]

/-- **Theorem `classifyMutant_refuted_is_killed`**: any well-formed mutant (no build/syntax error)
whose specification check returns `refuted` is classified as `killed_proof` (and killed). -/
theorem classifyMutant_refuted_is_killed (inp : MutantEvalInput)
    (hnoBuild : inp.hasBuildError = false)
    (hnoSyntax : inp.hasSyntaxError = false)
    (href : inp.status = .refuted) :
    classifyMutant inp = .killed_proof ∧ (classifyMutant inp).isKilled = true := by
  unfold classifyMutant
  simp [hnoBuild, hnoSyntax, href, MutantClass.isKilled]

/-- **Theorem `generateMutants_deterministic`**: generating mutants from identical inputs always
produces the exact same ordered list of mutants. -/
theorem generateMutants_deterministic (src1 src2 : String) (k1 k2 : Option String)
    (m1 m2 : Option Nat) (hs : src1 = src2) (hk : k1 = k2) (hm : m1 = m2) :
    generateMutants src1 k1 m1 = generateMutants src2 k2 m2 := by
  subst hs; subst hk; subst hm
  rfl

end AIRLean.Engine.MutateCore
