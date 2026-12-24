import Lean.Data.Json

/-!
# Pure Lean 4 Advisory AIR Barrier & Bounds-Guard Patch Synthesizer

Pure-Lean counterpart of `airlean/report/patch.py`'s candidate patch synthesis:
- Synthesizes minimal AIR `.ll` patches and unified diffs for:
  * **Barrier insertion** (`kind = .barrier`): inserts `tail call void @air.wg.barrier(...)`
    or `tail call void @air.simdgroup.barrier(...)` (with `mem_threadgroup` / `mem_device`
    flags) and adds the missing declaration before trailing `attributes #` / `!` metadata.
  * **Unsigned bounds guard** (`kind = .guard`): wraps an out-of-bounds `load` or `store`
    in an `icmp ult` branch guard (`%airlean.report.patch.ok`) + `phi` zero-fallback for loads.
  * **Alignment relaxation** (`kind = .alignment`): relaxes `, align N` to `, align 1`.
  * **Zero-initialization** (`kind = .init`): inserts a zero `store` before an uninitialized read.

All definitions are total (zero `sorry`, zero `partial def`).

## Headline Theorems
* `patchGen_barrier_inserts_call`: barrier patch synthesis always inserts the barrier call
  instruction into `patchedLines`.
* `patchGen_preserves_prefix`: for any valid site line (`1 ≤ line ≤ lines.length`), every
  line strictly preceding the edit site is preserved verbatim.
* `patchGen_guard_inserts_icmp`: bounds-guard synthesis always inserts the `icmp ult` check.
-/

namespace AIRLean.Report.PatchGen

open Lean

def patchPrefix : String := "airlean.report.patch"

inductive PatchKind where
  | barrier
  | guard
  | alignment
  | init
  deriving Repr, BEq, DecidableEq

def PatchKind.toString : PatchKind → String
  | .barrier => "barrier"
  | .guard => "guard"
  | .alignment => "alignment"
  | .init => "init"

def PatchKind.ofString (s : String) : PatchKind :=
  match s.trimAscii.toString.toLower with
  | "barrier" | "race" => .barrier
  | "guard" | "bounds" | "oob-read" | "oob-write" => .guard
  | "alignment" | "misaligned" => .alignment
  | "init" | "uninit-read" => .init
  | _ => .barrier

inductive BarrierScope where
  | threadgroup
  | device
  | simdgroup
  deriving Repr, BEq, DecidableEq

def BarrierScope.toString : BarrierScope → String
  | .threadgroup => "threadgroup"
  | .device => "device"
  | .simdgroup => "simdgroup"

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
  else if s.all (fun c => c.isAlphanum || c == '-' || c == '$' || c == '.' || c == '_') then
    "%" ++ s
  else
    s!"%\"{s}\""

def barrierFlags : BarrierScope → Nat
  | .threadgroup => 2
  | .device => 1
  | .simdgroup => 2

def barrierMslName : BarrierScope → String
  | .threadgroup => "threadgroup_barrier(mem_flags::mem_threadgroup)"
  | .device => "threadgroup_barrier(mem_flags::mem_device)"
  | .simdgroup => "simdgroup_barrier(mem_flags::mem_threadgroup)"

def barrierSymbol : BarrierScope → String
  | .threadgroup => "@air.wg.barrier"
  | .device => "@air.wg.barrier"
  | .simdgroup => "@air.simdgroup.barrier"

def barrierCallLine (scope : BarrierScope) : String :=
  s!"  tail call void {barrierSymbol scope}(i32 {barrierFlags scope}, i32 1)"

def barrierDeclLine (scope : BarrierScope) : String :=
  s!"declare void {barrierSymbol scope}(i32, i32)"

def guardIcmpLine (site : PatchSite) : String :=
  s!"  %{patchPrefix}.ok = icmp ult {site.idxTy} {formatRegRef site.indexReg}, {site.limitVal}"

/-- Replace the first occurrence of `needle` with `repl` in `s`. -/
def replaceFirst (s needle repl : String) : String :=
  if needle.isEmpty then s
  else
    match s.splitOn needle with
    | [] => s
    | [_] => s
    | before :: after => before ++ repl ++ needle.intercalate after

/-- Relax `, align N` to `, align 1` on a load/store line. -/
def relaxAlignLine (line : String) : String :=
  let parts := line.splitOn ", align "
  match parts with
  | before :: after :: rest =>
    let restToks := after.toList.dropWhile (fun c => '0' ≤ c && c ≤ '9')
    let tail := ", align ".intercalate rest
    let tailSep := if rest.isEmpty then "" else ", align " ++ tail
    before ++ ", align 1" ++ String.ofList restToks ++ tailSep
  | _ => line

/-- Find insertion index inside `suffix` before `attributes #` or `!` metadata. -/
def findMetaOffset (suffix : List String) : Nat :=
  let rec go (idx : Nat) : List String → Nat
    | [] => idx
    | l :: ls =>
      let t := l.trimAsciiStart.toString
      if t.startsWith "attributes #" || t.startsWith "!" then idx
      else go (idx + 1) ls
  go 0 suffix

/-- Render a standard unified diff hunk (`--- a/kernel.ll` / `+++ b/kernel.ll`). -/
def renderUnifiedDiff (oldStart oldCount newStart newCount : Nat)
    (ctxBefore removed added ctxAfter : List String) : String :=
  let hdr := [
    "--- a/kernel.ll",
    "+++ b/kernel.ll",
    s!"@@ -{oldStart},{oldCount} +{newStart},{newCount} @@"
  ]
  let body :=
    (ctxBefore.map fun l => " " ++ l) ++
    (removed.map fun l => "-" ++ l) ++
    (added.map fun l => "+" ++ l) ++
    (ctxAfter.map fun l => " " ++ l)
  "\n".intercalate (hdr ++ body)

/-- Synthesize an advisory AIR patch and unified diff for `site` in `lines`.
Guaranteed to preserve `lines.take (site.line - 1)` whenever `1 ≤ site.line ≤ lines.length`. -/
def patchGen (lines : List String) (site : PatchSite) : PatchResult :=
  if site.line = 0 ∨ site.line > lines.length then
    { ok := false
      kind := site.kind
      summary := s!"invalid line {site.line} for module with {lines.length} line(s)"
      patchedLines := lines
      diffLines := []
      unifiedDiff := "" }
  else
    let atIdx := site.line - 1
    let pref := lines.take atIdx
    let suffix := lines.drop atIdx
    let targetLine := suffix.headD ""
    let afterTarget := suffix.drop 1
    let ctxBefore := if atIdx == 0 then [] else [lines.getD (atIdx - 1) ""]
    let oldStart := if atIdx == 0 then 1 else atIdx
    match site.kind with
    | .barrier =>
      let call := barrierCallLine site.barrierScope
      let sym := barrierSymbol site.barrierScope
      let hasDecl := lines.any (fun l => l.contains sym)
      let suffixWithDecl :=
        if hasDecl then suffix
        else
          let off := findMetaOffset suffix
          suffix.take off ++ [barrierDeclLine site.barrierScope, ""] ++ suffix.drop off
      let patched := pref ++ [call] ++ suffixWithDecl
      let ctxAfter := [targetLine]
      let diffLines :=
        (ctxBefore.map fun l => "  " ++ l.trimAscii.toString) ++
        ["+ " ++ call.trimAscii.toString] ++
        (ctxAfter.map fun l => "  " ++ l.trimAscii.toString)
      let oldCnt := ctxBefore.length + ctxAfter.length
      let newCnt := oldCnt + 1
      let udiff := renderUnifiedDiff oldStart oldCnt oldStart newCnt ctxBefore [] [call] ctxAfter
      { ok := true
        kind := .barrier
        summary := s!"insert {barrierMslName site.barrierScope} before AIR line {site.line}"
        patchedLines := patched
        diffLines
        unifiedDiff := udiff }
    | .guard =>
      let okReg := s!"%{patchPrefix}.ok"
      let doLbl := s!"{patchPrefix}.do"
      let joinLbl := s!"{patchPrefix}.join"
      let tmpVal := s!"%{patchPrefix}.v"
      let icmp := guardIcmpLine site
      let head := [
        icmp,
        s!"  br i1 {okReg}, label %{doLbl}, label %{joinLbl}",
        s!"{doLbl}:"
      ]
      let body :=
        if site.isLoad then
          let res := formatRegRef site.resReg
          let guardedLoad := replaceFirst targetLine s!"{res} = " s!"{tmpVal} = "
          [ guardedLoad,
            s!"  br label %{joinLbl}",
            s!"{joinLbl}:",
            s!"  {res} = phi {site.valTy} [ {tmpVal}, %{doLbl} ], [ {site.zeroLit}, {formatRegRef site.predLabel} ]" ]
        else
          [ targetLine,
            s!"  br label %{joinLbl}",
            s!"{joinLbl}:" ]
      let inserted := head ++ body
      let patched := pref ++ inserted ++ afterTarget
      let diffLines :=
        ["- " ++ targetLine.trimAscii.toString] ++
        (inserted.map fun l => "+ " ++ l.trimAscii.toString)
      let ctxAfter := match afterTarget with | x :: _ => [x] | [] => []
      let oldCnt := ctxBefore.length + 1 + ctxAfter.length
      let newCnt := ctxBefore.length + inserted.length + ctxAfter.length
      let udiff :=
        renderUnifiedDiff oldStart oldCnt oldStart newCnt ctxBefore [targetLine] inserted ctxAfter
      let what := if site.isLoad then "read (which then gives 0)" else "write"
      { ok := true
        kind := .guard
        summary :=
          s!"guard AIR line {site.line}: skip the {what} when index {formatRegRef site.indexReg} " ++
          s!"is not below {site.limitVal}, the element count of {site.bufferName} " ++
          s!"[[buffer({site.locationIndex})]] in this launch"
        patchedLines := patched
        diffLines
        unifiedDiff := udiff }
    | .alignment =>
      let updated := relaxAlignLine targetLine
      let patched := pref ++ [updated] ++ afterTarget
      let diffLines := ["- " ++ targetLine.trimAscii.toString, "+ " ++ updated.trimAscii.toString]
      let ctxAfter := match afterTarget with | x :: _ => [x] | [] => []
      let oldCnt := ctxBefore.length + 1 + ctxAfter.length
      let udiff :=
        renderUnifiedDiff oldStart oldCnt oldStart oldCnt ctxBefore [targetLine] [updated] ctxAfter
      { ok := true
        kind := .alignment
        summary :=
          s!"relax alignment at AIR line {site.line} to align 1 (use packed/unaligned access in MSL)"
        patchedLines := patched
        diffLines
        unifiedDiff := udiff }
    | .init =>
      let ptr := formatRegRef site.initPtr
      let stmt := s!"  store {site.valTy} {site.zeroLit}, {site.valTy}* {ptr}"
      let patched := pref ++ [stmt] ++ suffix
      let diffLines := ["+ " ++ stmt.trimAscii.toString, "  " ++ targetLine.trimAscii.toString]
      let ctxAfter := [targetLine]
      let oldCnt := ctxBefore.length + ctxAfter.length
      let udiff :=
        renderUnifiedDiff oldStart oldCnt oldStart (oldCnt + 1) ctxBefore [] [stmt] ctxAfter
      { ok := true
        kind := .init
        summary := s!"zero-initialise {ptr} ({site.valTy}) before AIR line {site.line}"
        patchedLines := patched
        diffLines
        unifiedDiff := udiff }

/-- Optional post-pass to rewrite predecessor labels in successor `phi` instructions
after a bounds-guard splits a basic block. -/
def rewritePhiLines (lines : List String) (phiLines : List Nat) (predLabel : String) :
    List String :=
  let oldPred := s!", {formatRegRef predLabel} ]"
  let newPred := s!", %{patchPrefix}.join ]"
  let rec go (lineNo : Nat) : List String → List String
    | [] => []
    | l :: ls =>
      let l' := if phiLines.contains lineNo then l.replace oldPred newPred else l
      l' :: go (lineNo + 1) ls
  go 1 lines

/-! ## Headline Theorems -/

/-- Headline theorem 1: synthesizing a barrier patch at a valid line always inserts the
barrier call instruction into `patchedLines`. -/
theorem patchGen_barrier_inserts_call (lines : List String) (site : PatchSite)
    (hKind : site.kind = .barrier) (hLo : 1 ≤ site.line) (hHi : site.line ≤ lines.length) :
    barrierCallLine site.barrierScope ∈ (patchGen lines site).patchedLines := by
  unfold patchGen
  have hcond : ¬ (site.line = 0 ∨ site.line > lines.length) := by omega
  simp only [hcond, ↓reduceIte, hKind]
  simp

/-- Headline theorem 2: for any patch kind at a valid line, all lines strictly before
`site.line` are preserved verbatim at the prefix of `patchedLines`. -/
theorem patchGen_preserves_prefix (lines : List String) (site : PatchSite)
    (hLo : 1 ≤ site.line) (hHi : site.line ≤ lines.length) :
    (patchGen lines site).patchedLines.take (site.line - 1) = lines.take (site.line - 1) := by
  unfold patchGen
  have hcond : ¬ (site.line = 0 ∨ site.line > lines.length) := by omega
  simp only [hcond, ↓reduceIte]
  have hlen : (lines.take (site.line - 1)).length = site.line - 1 := by
    rw [List.length_take]; omega
  cases hK : site.kind <;> simp only [List.append_assoc]
  · rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  · rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  · rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  · rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

/-- Bonus theorem: synthesizing a bounds-guard patch always inserts the `icmp ult` guard line. -/
theorem patchGen_guard_inserts_icmp (lines : List String) (site : PatchSite)
    (hKind : site.kind = .guard) (hLo : 1 ≤ site.line) (hHi : site.line ≤ lines.length) :
    guardIcmpLine site ∈ (patchGen lines site).patchedLines := by
  unfold patchGen
  have hcond : ¬ (site.line = 0 ∨ site.line > lines.length) := by omega
  simp only [hcond, ↓reduceIte, hKind]
  simp

/-! ## JSON Serialization & Parsing -/

def PatchResult.toJson (r : PatchResult) : Json :=
  Json.mkObj [
    ("ok", .bool r.ok),
    ("kind", .str r.kind.toString),
    ("summary", .str r.summary),
    ("patched_lines", .arr (r.patchedLines.map .str).toArray),
    ("diff", .arr (r.diffLines.map .str).toArray),
    ("unified_diff", .str r.unifiedDiff)
  ]

private def jGet (j : Json) (k : String) : Json :=
  (j.getObjVal? k).toOption.getD .null

private def jStr (j : Json) (k : String) (d : String := "") : String :=
  match jGet j k with | .str s => s | _ => d

private def jNat (j : Json) (k : String) (d : Nat := 0) : Nat :=
  match jGet j k with
  | .num ⟨m, 0⟩ => if m ≥ 0 then m.toNat else d
  | _ => d

private def jBool (j : Json) (k : String) (d : Bool := false) : Bool :=
  match jGet j k with | .bool b => b | _ => d

def PatchSite.fromJson (j : Json) : PatchSite :=
  let indexReg :=
    let s1 := jStr j "indexReg"
    if !s1.isEmpty then s1 else jStr j "index_reg" "%idx"
  let idxTy :=
    let s1 := jStr j "idxTy"
    if !s1.isEmpty then s1 else jStr j "idx_ty" "i32"
  let limitVal :=
    match jGet j "limitVal" with
    | .num ⟨m, 0⟩ => if m ≥ 0 then m.toNat else 0
    | _ => jNat j "limit_val" 0
  let barrierScopeStr :=
    let s1 := jStr j "barrierScope"
    if !s1.isEmpty then s1 else jStr j "barrier_scope" "threadgroup"
  let isLoad :=
    match jGet j "isLoad" with
    | .bool b => b
    | _ => match jGet j "is_load" with
      | .bool b => b
      | _ => jStr j "op" == "load"
  { line := jNat j "line" 0
    kind := PatchKind.ofString (jStr j "kind" "barrier")
    indexReg
    idxTy
    limitVal
    barrierScope := BarrierScope.ofString barrierScopeStr
    isLoad
    resReg :=
      let s1 := jStr j "resReg"
      if !s1.isEmpty then s1 else jStr j "res_reg" "%val"
    valTy :=
      let s1 := jStr j "valTy"
      if !s1.isEmpty then s1 else jStr j "val_ty" "float"
    zeroLit :=
      let s1 := jStr j "zeroLit"
      if !s1.isEmpty then s1 else jStr j "zero_lit" "0.0"
    predLabel :=
      let s1 := jStr j "predLabel"
      if !s1.isEmpty then s1 else jStr j "pred_label" "%entry"
    bufferName := jStr j "buffer_name" "buffer"
    locationIndex := jNat j "location_index" 0
    initPtr := jStr j "init_ptr" "%slot" }

end AIRLean.Report.PatchGen
