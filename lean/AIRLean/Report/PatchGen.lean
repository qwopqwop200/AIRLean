import AIRLean.JsonUtil

/-!
# Pure Lean 4 Advisory AIR Barrier & Bounds-Guard Patch Synthesizer

Pure-Lean candidate AIR patch synthesis (`Cmd.ReportCmd`): synthesizes minimal AIR `.ll`
patches and unified diffs for barrier insertion, unsigned bounds guards, alignment relaxation,
and zero-initialization. All definitions are total (zero `sorry`, zero `partial def`).
-/

namespace AIRLean.Report.PatchGen

open Lean AIRLean.JsonUtil

def patchPrefix : String := "airlean.report.patch"

inductive PatchKind where
  | barrier | guard | alignment | init
  deriving Repr, BEq, DecidableEq

def PatchKind.toString : PatchKind → String
  | .barrier => "barrier" | .guard => "guard" | .alignment => "alignment" | .init => "init"

def PatchKind.ofString (s : String) : PatchKind :=
  match s.trimAscii.toString.toLower with
  | "barrier" | "race" => .barrier
  | "guard" | "bounds" | "oob-read" | "oob-write" => .guard
  | "alignment" | "misaligned" => .alignment
  | "init" | "uninit-read" => .init
  | _ => .barrier

inductive BarrierScope where
  | threadgroup | device | simdgroup
  deriving Repr, BEq, DecidableEq

def BarrierScope.toString : BarrierScope → String
  | .threadgroup => "threadgroup" | .device => "device" | .simdgroup => "simdgroup"

def BarrierScope.ofString (s : String) : BarrierScope :=
  match s.trimAscii.toString.toLower with
  | "device" | "mem_device" => .device
  | "simdgroup" | "simd" | "race-same-simdgroup" => .simdgroup
  | _ => .threadgroup

structure PatchSite where
  line : Nat
  kind : PatchKind
  indexReg : String := "%idx"
  idxTy : String := "i32"
  limitVal : Nat := 0
  barrierScope : BarrierScope := .threadgroup
  isLoad : Bool := false
  resReg : String := "%val"
  valTy : String := "float"
  zeroLit : String := "0.0"
  predLabel : String := "%entry"
  bufferName : String := "buffer"
  locationIndex : Nat := 0
  initPtr : String := "%slot"
  deriving Repr, BEq, DecidableEq

structure PatchResult where
  ok : Bool
  kind : PatchKind
  summary : String
  patchedLines : List String
  diffLines : List String
  unifiedDiff : String
  deriving Repr, BEq, DecidableEq

/-! ## Barrier, Guard, Alignment & Init Synthesizers -/

/-- Normalize an SSA register name so it starts with `%`. -/
def formatRegRef (name : String) : String :=
  let s := name.trimAscii.toString
  if s.startsWith "%" then s
  else if s.all (fun c => c.isAlphanum || c == '-' || c == '$' || c == '.' || c == '_') then "%" ++ s
  else s!"%\"{s}\""

private def barrierSpec : BarrierScope → Nat × String × String
  | .threadgroup => (2, "threadgroup_barrier(mem_flags::mem_threadgroup)", "@air.wg.barrier")
  | .device => (1, "threadgroup_barrier(mem_flags::mem_device)", "@air.wg.barrier")
  | .simdgroup => (2, "simdgroup_barrier(mem_flags::mem_threadgroup)", "@air.simdgroup.barrier")

def barrierCallLine (scope : BarrierScope) : String :=
  let (flags, _, sym) := barrierSpec scope
  s!"  tail call void {sym}(i32 {flags}, i32 1)"

def barrierDeclLine (scope : BarrierScope) : String :=
  s!"declare void {(barrierSpec scope).2.2}(i32, i32)"

def guardIcmpLine (site : PatchSite) : String :=
  s!"  %{patchPrefix}.ok = icmp ult {site.idxTy} {formatRegRef site.indexReg}, {site.limitVal}"

/-- Replace the first occurrence of `needle` with `repl` in `s`. -/
def replaceFirst (s needle repl : String) : String :=
  if needle.isEmpty then s
  else match s.splitOn needle with
    | before :: a :: rest => before ++ repl ++ needle.intercalate (a :: rest)
    | _ => s

/-- Relax `, align N` to `, align 1` on a load/store line. -/
def relaxAlignLine (line : String) : String :=
  match line.splitOn ", align " with
  | before :: after :: rest =>
    let restToks := after.toList.dropWhile (fun c => '0' ≤ c && c ≤ '9')
    let tailSep := if rest.isEmpty then "" else ", align " ++ ", align ".intercalate rest
    before ++ ", align 1" ++ String.ofList restToks ++ tailSep
  | _ => line

/-- Find insertion index inside `suffix` before `attributes #` or `!` metadata. -/
def findMetaOffset (suffix : List String) : Nat :=
  (suffix.findIdx? fun l =>
    let t := l.trimAsciiStart.toString
    t.startsWith "attributes #" || t.startsWith "!").getD suffix.length

/-- Render a standard unified diff hunk (`--- a/kernel.ll` / `+++ b/kernel.ll`). -/
def renderUnifiedDiff (oldStart oldCount newStart newCount : Nat)
    (ctxBefore removed added ctxAfter : List String) : String :=
  let hdr := ["--- a/kernel.ll", "+++ b/kernel.ll", s!"@@ -{oldStart},{oldCount} +{newStart},{newCount} @@"]
  let body := ctxBefore.map (" " ++ ·) ++ removed.map ("-" ++ ·) ++ added.map ("+" ++ ·) ++ ctxAfter.map (" " ++ ·)
  "\n".intercalate (hdr ++ body)

/-- Synthesize an advisory AIR patch and unified diff for `site` in `lines`.
Guaranteed to preserve `lines.take (site.line - 1)` whenever `1 ≤ site.line ≤ lines.length`. -/
def patchGen (lines : List String) (site : PatchSite) : PatchResult :=
  if site.line = 0 ∨ site.line > lines.length then
    { ok := false, kind := site.kind,
      summary := s!"invalid line {site.line} for module with {lines.length} line(s)",
      patchedLines := lines, diffLines := [], unifiedDiff := "" }
  else
    let atIdx := site.line - 1
    let pref := lines.take atIdx
    let suffix := lines.drop atIdx
    let targetLine := suffix.headD ""
    let afterTarget := suffix.drop 1
    let ctxBefore := if atIdx == 0 then [] else [lines.getD (atIdx - 1) ""]
    let oldStart := if atIdx == 0 then 1 else atIdx
    let dl (pfx : String) (xs : List String) : List String := xs.map fun l => pfx ++ l.trimAscii.toString
    let mkResult (removed added tail diffLines : List String) (summary : String) : PatchResult :=
      let ctxAfter := if removed.isEmpty then [targetLine] else afterTarget.take 1
      let oldCnt := ctxBefore.length + removed.length + ctxAfter.length
      let newCnt := ctxBefore.length + added.length + ctxAfter.length
      { ok := true, kind := site.kind, summary,
        patchedLines := pref ++ added ++ tail, diffLines,
        unifiedDiff := renderUnifiedDiff oldStart oldCnt oldStart newCnt ctxBefore removed added ctxAfter }
    match site.kind with
    | .barrier =>
      let call := barrierCallLine site.barrierScope
      let (_, mslName, sym) := barrierSpec site.barrierScope
      let tail :=
        if lines.any (·.contains sym) then suffix
        else let off := findMetaOffset suffix; suffix.take off ++ [barrierDeclLine site.barrierScope, ""] ++ suffix.drop off
      mkResult [] [call] tail (dl "  " ctxBefore ++ dl "+ " [call] ++ dl "  " [targetLine])
        s!"insert {mslName} before AIR line {site.line}"
    | .guard =>
      let doLbl := s!"{patchPrefix}.do"
      let joinLbl := s!"{patchPrefix}.join"
      let tmpVal := s!"%{patchPrefix}.v"
      let head := [guardIcmpLine site, s!"  br i1 %{patchPrefix}.ok, label %{doLbl}, label %{joinLbl}", s!"{doLbl}:"]
      let body :=
        if site.isLoad then
          let res := formatRegRef site.resReg
          [replaceFirst targetLine s!"{res} = " s!"{tmpVal} = ", s!"  br label %{joinLbl}", s!"{joinLbl}:",
           s!"  {res} = phi {site.valTy} [ {tmpVal}, %{doLbl} ], [ {site.zeroLit}, {formatRegRef site.predLabel} ]"]
        else [targetLine, s!"  br label %{joinLbl}", s!"{joinLbl}:"]
      let inserted := head ++ body
      let what := if site.isLoad then "read (which then gives 0)" else "write"
      mkResult [targetLine] inserted afterTarget (dl "- " [targetLine] ++ dl "+ " inserted)
        (s!"guard AIR line {site.line}: skip the {what} when index {formatRegRef site.indexReg} " ++
         s!"is not below {site.limitVal}, the element count of {site.bufferName} " ++
         s!"[[buffer({site.locationIndex})]] in this launch")
    | .alignment =>
      let updated := relaxAlignLine targetLine
      mkResult [targetLine] [updated] afterTarget (dl "- " [targetLine] ++ dl "+ " [updated])
        s!"relax alignment at AIR line {site.line} to align 1 (use packed/unaligned access in MSL)"
    | .init =>
      let ptr := formatRegRef site.initPtr
      let stmt := s!"  store {site.valTy} {site.zeroLit}, {site.valTy}* {ptr}"
      mkResult [] [stmt] suffix (dl "+ " [stmt] ++ dl "  " [targetLine])
        s!"zero-initialise {ptr} ({site.valTy}) before AIR line {site.line}"

/-- Optional post-pass to rewrite predecessor labels in successor `phi` instructions
after a bounds-guard splits a basic block. -/
def rewritePhiLines (lines : List String) (phiLines : List Nat) (predLabel : String) :
    List String :=
  let oldPred := s!", {formatRegRef predLabel} ]"
  let newPred := s!", %{patchPrefix}.join ]"
  lines.zipIdx.map fun (l, idx) => if phiLines.contains (idx + 1) then l.replace oldPred newPred else l

/-! ## Headline Theorems -/

/-- Headline theorem 1: synthesizing a barrier patch at a valid line always inserts the
barrier call instruction into `patchedLines`. -/
theorem patchGen_barrier_inserts_call (lines : List String) (site : PatchSite)
    (hKind : site.kind = .barrier) (hLo : 1 ≤ site.line) (hHi : site.line ≤ lines.length) :
    barrierCallLine site.barrierScope ∈ (patchGen lines site).patchedLines := by
  unfold patchGen
  have hcond : ¬ (site.line = 0 ∨ site.line > lines.length) := by omega
  simp [hcond, hKind]

/-- Headline theorem 2: for any patch kind at a valid line, all lines strictly before
`site.line` are preserved verbatim at the prefix of `patchedLines`. -/
theorem patchGen_preserves_prefix (lines : List String) (site : PatchSite)
    (hLo : 1 ≤ site.line) (hHi : site.line ≤ lines.length) :
    (patchGen lines site).patchedLines.take (site.line - 1) = lines.take (site.line - 1) := by
  unfold patchGen
  have hcond : ¬ (site.line = 0 ∨ site.line > lines.length) := by omega
  simp only [hcond, ↓reduceIte]
  have hlen : (lines.take (site.line - 1)).length = site.line - 1 := by rw [List.length_take]; omega
  cases site.kind <;> simp only [List.append_assoc] <;>
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

/-- Bonus theorem: synthesizing a bounds-guard patch always inserts the `icmp ult` guard line. -/
theorem patchGen_guard_inserts_icmp (lines : List String) (site : PatchSite)
    (hKind : site.kind = .guard) (hLo : 1 ≤ site.line) (hHi : site.line ≤ lines.length) :
    guardIcmpLine site ∈ (patchGen lines site).patchedLines := by
  unfold patchGen
  have hcond : ¬ (site.line = 0 ∨ site.line > lines.length) := by omega
  simp [hcond, hKind]

/-! ## JSON Serialization & Parsing -/

def PatchResult.toJson (r : PatchResult) : Json :=
  Json.mkObj [
    ("ok", .bool r.ok), ("kind", .str r.kind.toString), ("summary", .str r.summary),
    ("patched_lines", jStrArr r.patchedLines), ("diff", jStrArr r.diffLines),
    ("unified_diff", .str r.unifiedDiff)
  ]

def PatchSite.fromJson (j : Json) : PatchSite :=
  let str2 (k1 k2 d : String) : String := (jStrNE? j k1).getD (jStr j k2 d)
  { line := jNat j "line",
    kind := PatchKind.ofString (jStr j "kind" "barrier"),
    indexReg := str2 "indexReg" "index_reg" "%idx",
    idxTy := str2 "idxTy" "idx_ty" "i32",
    limitVal := (jNat? j "limitVal").getD (jNat j "limit_val" 0),
    barrierScope := BarrierScope.ofString (str2 "barrierScope" "barrier_scope" "threadgroup"),
    isLoad := (jBool? j "isLoad" <|> jBool? j "is_load").getD (jStr j "op" == "load"),
    resReg := str2 "resReg" "res_reg" "%val",
    valTy := str2 "valTy" "val_ty" "float",
    zeroLit := str2 "zeroLit" "zero_lit" "0.0",
    predLabel := str2 "predLabel" "pred_label" "%entry",
    bufferName := jStr j "buffer_name" "buffer",
    locationIndex := jNat j "location_index",
    initPtr := jStr j "init_ptr" "%slot" }

end AIRLean.Report.PatchGen
