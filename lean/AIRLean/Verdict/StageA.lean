import AIRLean.Verdict.Guards

/-!
# Stage A's rules (`AIRLean.Native.Pipeline` / `lean/ffi/metal_host.m`)

Stage A replays a launch on the GPU under Metal's shader validation layer and, optionally,
several times without it. The validation message and the differing outputs are observations
(trusted inputs: hashed and quoted, not checked); the reasoning from them is here:

* `parseValidation`: the reports in the validation layer's messages (`gpucheck._parse_validation`:
  an invalid load, store or atomic with its address space and offset or GPU address, the
  compute function the message names, a stack overflow, a Metal 4 tensor alignment error, the
  GPU stack frame that follows);
* `validationTier`: an out-of-bounds, stack-overflow, or Metal 4 tensor-alignment report is
  CONFIRMED only when every input of the replay
  was exact, the report is about this launch (it names this kernel or no function) and not a
  possible late report of an earlier replay in the same worker, the replay rewrote no recorded
  GPU address that may be data, and, for a report by GPU address, the kernel cannot load a
  pointer from memory (a stored address the recorder did not resolve points nowhere in the
  replay); unknown counts as "can" (`validation_confirmed`);
* `nondetTier`: outputs that differ across identical replays are a CONFIRMED race only for a
  kernel without atomics on exact inputs, with no pointer fixups (each replay writes its own
  addresses) and no out-of-bounds report in the launch (`nondet_confirmed`).
-/

namespace AIRLean.Verdict

/-- One report of the validation layer. -/
structure Report where
  op : String
  space : String
  offset : Option Nat
  address : Option String
  function : Option String
  frame : Option String
  deriving BEq, Repr

def lower (c : Char) : Bool := 'a' ≤ c && c ≤ 'z'
def isHex (c : Char) : Bool := c.isDigit || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')

/-- Strip literal `p` from the front. -/
def lit (p : String) (cs : List Char) : Option (List Char) :=
  if p.toList.isPrefixOf cs then some (cs.drop p.length) else none

/-- One or more characters of a class, greedy. -/
def plus (ok : Char → Bool) (cs : List Char) : Option (List Char × List Char) :=
  let w := cs.takeWhile ok
  if w.isEmpty then none else some (w, cs.drop w.length)

/-- One match of `_VAL_RE`: the operation, the first and the full address space, the offset as
written (digits) or the GPU address, and the text after the match. -/
structure ValMatch where
  op : String
  space1 : String
  space : String
  offset : Option String
  address : Option String
  rest : List Char

/-- Metal address spaces accepted in the macOS 15/26 `Invalid <space> <op> at ...` format. -/
def addrSpaces : List String := ["device", "constant", "threadgroup", "thread"]

/-- `at (?:offset (\d+)|GPU address (0x[0-9a-fA-F]+))` after the operation and address space. -/
def valLoc (op s1 space : String) (cs : List Char) : Option ValMatch := do
  let cs ← lit " at " cs
  match lit "offset " cs >>= plus Char.isDigit with
  | some (ds, rest) => some ⟨op, s1, space, some (String.ofList ds), none, rest⟩
  | none => do
    let (h, rest) ← lit "GPU address 0x" cs >>= plus isHex
    pure ⟨op, s1, space, none, some ("0x" ++ String.ofList h), rest⟩

/-- `in '([a-z]+)'(?: or '([a-z]+)')? address space at (?:offset (\d+)|GPU address (0x[0-9a-fA-F]+))`
after the operation `op` (macOS 27+ format). -/
def valTail (op : String) (cs : List Char) : Option ValMatch := do
  let cs ← lit " in '" cs
  let (s1, cs) ← plus lower cs
  let cs ← lit "'" cs
  let s1 := String.ofList s1
  let after (space : String) (cs : List Char) : Option ValMatch := do
    let cs ← lit " address space" cs
    valLoc op s1 space cs
  let two : Option ValMatch := do
    let cs ← lit " or '" cs
    let (s2, cs) ← plus lower cs
    let cs ← lit "'" cs
    after (s1 ++ "/" ++ String.ofList s2) cs
  two.orElse fun _ => after s1 cs

/-- `(device|constant|threadgroup|thread) (load|store|atomic[a-z ]*) at (?:offset (\d+)|GPU address (0x[0-9a-fA-F]+))`
after `"Invalid "` (macOS 15/26 format). -/
def valSpaceOp (cs : List Char) : Option ValMatch := do
  let (s1c, cs) ← plus lower cs
  let s1 := String.ofList s1c
  if !addrSpaces.contains s1 then none
  let cs ← lit " " cs
  match lit "load" cs >>= valLoc "load" s1 s1 with
  | some r => some r
  | none =>
    match lit "store" cs >>= valLoc "store" s1 s1 with
    | some r => some r
    | none => do
      let r ← lit "atomic" cs
      let run := r.takeWhile fun c => lower c || c == ' '
      (List.range (run.length + 1)).reverse.findSome? fun k =>
        valLoc ("atomic" ++ String.ofList (run.take k)) s1 s1 (r.drop k)

/-- `_VAL_RE` at the start of `cs`, matching both macOS 27+ (`Invalid <op> in '<space>' ...`) and
macOS 15/26 (`Invalid <space> <op> at ...`) formats, with the backtracking of the greedy
`atomic[a-z ]*` (longest run first). -/
def valAt (cs : List Char) : Option ValMatch := do
  let cs ← lit "Invalid " cs
  let opFirst : Option ValMatch :=
    match lit "load" cs >>= valTail "load" with
    | some r => some r
    | none =>
      match lit "store" cs >>= valTail "store" with
      | some r => some r
      | none => do
        let r ← lit "atomic" cs
        let run := r.takeWhile fun c => lower c || c == ' '
        (List.range (run.length + 1)).reverse.findSome? fun k =>
          valTail ("atomic" ++ String.ofList (run.take k)) (r.drop k)
  opFirst.orElse fun _ => valSpaceOp cs

/-- Every non-overlapping match of `_VAL_RE` in a message, left to right (`re.finditer`). -/
def valMatches (m : String) : List ValMatch :=
  let rec go (fuel : Nat) (cs : List Char) : List ValMatch :=
    match fuel, cs with
    | 0, _ => []
    | _, [] => []
    | f + 1, c :: rest =>
      match valAt (c :: rest) with
      | some v => v :: go f v.rest
      | none => go f rest
  go (m.length + 1) m.toList

/-- `_FUNCTION_RE.search` / `live._KERNEL`: the shader function a message names:
either `(?:executing|used in) (?:compute|kernel|vertex|fragment|mesh|object) function:? "([^"]+)"`
anywhere, or a line starting with
`(?:compute|kernel|vertex|fragment|mesh|object) function: "([^"]+)"` (Metal 4 tensor validation format). -/
def functionOf (m : String) : Option String :=
  let stageNames : List String :=
    ["compute", "kernel", "vertex", "fragment", "mesh", "object"]
  let stageFn (suffix : String) (cs : List Char) : Option (List Char) :=
    stageNames.findSome? fun st => lit (st ++ suffix) cs
  let quotedFn (cs : List Char) : Option String := do
    let cs ← stageFn " function" cs
    let cs := (lit ":" cs).getD cs
    let cs ← lit " \"" cs
    let (name, cs) ← plus (· != '"') cs
    let _ ← lit "\"" cs
    pure (String.ofList name)
  let at? (cs : List Char) : Option String := do
    let cs ← (lit "executing " cs).orElse fun _ => lit "used in " cs
    quotedFn cs
  let lineFn (cs : List Char) : Option String := do
    let cs ← stageFn " function: \"" cs
    let (name, cs) ← plus (· != '"') cs
    let _ ← lit "\"" cs
    pure (String.ofList name)
  let rec go : List Char → Option String
    | [] => none
    | c :: cs => (at? (c :: cs)).orElse fun _ => go cs
  let rec goLines (atStart : Bool) : List Char → Option String
    | [] => none
    | c :: cs =>
      (if atStart then lineFn (c :: cs) else none).orElse fun _ => goLines (c == '\n') cs
  (go m.toList).orElse fun _ => goLines true m.toList

/-- Metal 4 shader validation tensor-alignment error:
`Tensor <non-newline> is not aligned to <digits> byte(s)`. -/
def hasTensorAlign (m : String) : Bool :=
  let matchAt (cs : List Char) : Bool :=
    match lit "Tensor " cs with
    | none => false
    | some rest =>
      let line := rest.takeWhile (· != '\n')
      let rec find (xs : List Char) : Bool :=
        match xs with
        | [] => false
        | _ :: ys =>
          match lit " is not aligned to " xs >>= plus Char.isDigit with
          | some (_, tail) => (lit " byte" tail).isSome
          | none => find ys
      find line
  let rec go : List Char → Bool
    | [] => false
    | c :: cs => matchAt (c :: cs) || go cs
  go m.toList

/-- `gpucheck._parse_validation`. -/
def parseValidation (msgs : List String) : List Report := Id.run do
  let mut out : Array Report := #[]
  let mut seen : List String := []
  let mut last : List Nat := []
  for m in msgs do
    if startsWith m "* frame #" then
      for i in last do
        out := out.modify i fun v => { v with frame := v.frame.orElse fun _ => some m }
      last := []
      continue
    last := []
    let fn := functionOf m
    if (["compute", "kernel", "vertex", "fragment", "mesh", "object"].any fun st =>
        contains m s!"Stack Overflow executing {st} function") && !seen.contains "stack" then
      seen := "stack" :: seen
      out := out.push { op := "stack", space := "", offset := none, address := none, function := fn,
                        frame := none }
    if hasTensorAlign m then
      let key := "tensor-align\x00" ++ (fn.map ("\x02" ++ ·)).getD "\x01"
      if !seen.contains key then
        seen := key :: seen
        out := out.push { op := "tensor-align", space := "tensor", offset := none, address := none,
                          function := fn, frame := none }
        last := last ++ [out.size - 1]
    for v in valMatches m do
      -- the key of `_parse_validation`: (op, first space, offset digits or address, function)
      let key := v.op ++ "\x00" ++ v.space1 ++ "\x00" ++ (v.offset.orElse fun _ => v.address).getD "" ++
        "\x00" ++ (fn.map ("\x02" ++ ·)).getD "\x01"
      if seen.contains key then continue
      seen := key :: seen
      out := out.push { op := v.op, space := v.space, offset := v.offset.map (digitsVal ·.toList),
                        address := v.address, function := fn, frame := none }
      last := last ++ [out.size - 1]
  return out.toList

/-- `gpucheck.finding_kind`. -/
def findingKind (op : String) : String :=
  if op == "stack" then "stack-overflow"
  else if op == "tensor-align" then "misaligned"
  else if op == "store" then "oob-write"
  else if op == "load" || startsWith op "atomic" then "oob-read"
  else "gpu-validation"

/-- The report `_parse_validation` gives when it understands no message. -/
def unparsed : Report := { op := "?", space := "?", offset := none, address := none, function := none, frame := none }

/-- `gpucheck.about`: the report names this kernel or no function. -/
def about (r : Report) (kernel : String) : Bool := r.function.all (· == kernel)

/-- The tier of one report (`gpucheck.validation_findings`). `exact`: every input of the
replay was exact; `late`: the report may be a late one of an earlier replay in the worker;
`sure`: every recorded GPU address the replay rewrote is a pointer; `mayFormPointers`: the
kernel can load a pointer from memory (`none`: not known). -/
def validationTier (exact late sure : Bool) (mayFormPointers : Option Bool) (kernel : String)
    (r : Report) : String :=
  if GPU_VALIDATION_KINDS.contains (findingKind r.op) && exact && about r kernel && !late &&
      !(r.address.isSome && mayFormPointers != some false) && sure then CONFIRMED
  else SUSPECT

/-- The tier of a nondeterminism finding, `none` when there is none: `exact` inputs, `plainOk`
the plain replay ran, `atomics` the kernel's AIR uses atomics (`none`: not known), `differs`
some buffer differed across replays, `fixups` the replay rewrote stored pointers, `oob` the
validation replay reported out-of-bounds accesses. -/
def nondetTier (exact plainOk : Bool) (atomics : Option Bool) (differs fixups oob : Bool) :
    Option String :=
  if exact && plainOk && atomics == some false && differs then
    some (if fixups || oob then SUSPECT else CONFIRMED)
  else none

/-! ## Theorems -/

theorem validation_confirmed {exact late sure : Bool} {mfp : Option Bool} {kernel : String}
    {r : Report} (h : validationTier exact late sure mfp kernel r = CONFIRMED) :
    findingKind r.op ∈ GPU_VALIDATION_KINDS ∧ exact ∧ (r.function = none ∨ r.function = some kernel) ∧ !late ∧
      sure ∧ (r.address = none ∨ mfp = some false) := by
  unfold validationTier at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_imp, List.contains_iff_mem] at hc
    refine ⟨hc.1.1.1.1.1, hc.1.1.1.1.2, ?_, by simp [hc.1.1.2], hc.2, ?_⟩
    · have := hc.1.1.1.2
      unfold about at this
      cases hf : r.function <;> simp_all
    · have := hc.1.2
      cases ha : r.address <;> simp_all
  · simp [SUSPECT, CONFIRMED] at h

theorem nondet_confirmed {exact plainOk differs fixups oob : Bool} {atomics : Option Bool}
    (h : nondetTier exact plainOk atomics differs fixups oob = some CONFIRMED) :
    exact ∧ plainOk ∧ atomics = some false ∧ differs ∧ !fixups ∧ !oob := by
  unfold nondetTier at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    cases fixups <;> cases oob <;> simp_all [SUSPECT, CONFIRMED]
  · cases h

end AIRLean.Verdict
