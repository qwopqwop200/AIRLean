import AIRLean.Verdict.Guards

/-! # Stage A's rules (`AIRLean.Native.Pipeline` / `lean/ffi/metal_host.m`) -/

namespace AIRLean.Verdict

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

def lit (p : String) (cs : List Char) : Option (List Char) :=
  if p.toList.isPrefixOf cs then some (cs.drop p.length) else none

def plus (ok : Char → Bool) (cs : List Char) : Option (List Char × List Char) :=
  let w := cs.takeWhile ok; if w.isEmpty then none else some (w, cs.drop w.length)

structure ValMatch where
  op : String
  space1 : String
  space : String
  offset : Option String
  address : Option String
  rest : List Char

def addrSpaces : List String := ["device", "constant", "threadgroup", "thread"]
private def stageNames : List String := ["compute", "kernel", "vertex", "fragment", "mesh", "object"]

private def matchValOp (tail : String → List Char → Option ValMatch) (cs : List Char) : Option ValMatch :=
  (lit "load" cs >>= tail "load") <|> (lit "store" cs >>= tail "store") <|> do
    let r ← lit "atomic" cs
    let run := r.takeWhile fun c => lower c || c == ' '
    (List.range (run.length + 1)).reverse.findSome? fun k =>
      tail ("atomic" ++ String.ofList (run.take k)) (r.drop k)

def valLoc (op s1 space : String) (cs : List Char) : Option ValMatch := do
  let cs ← lit " at " cs
  match lit "offset " cs >>= plus Char.isDigit with
  | some (ds, rest) => some ⟨op, s1, space, some (String.ofList ds), none, rest⟩
  | none => do
    let (h, rest) ← lit "GPU address 0x" cs >>= plus isHex
    pure ⟨op, s1, space, none, some ("0x" ++ String.ofList h), rest⟩

def valTail (op : String) (cs : List Char) : Option ValMatch := do
  let (s1, cs) ← lit " in '" cs >>= plus lower
  let cs ← lit "'" cs; let s1 := String.ofList s1
  let after (space : String) (cs : List Char) := lit " address space" cs >>= valLoc op s1 space
  (do let (s2, cs) ← lit " or '" cs >>= plus lower; lit "'" cs >>= after (s1 ++ "/" ++ String.ofList s2)) <|>
    after s1 cs

def valSpaceOp (cs : List Char) : Option ValMatch := do
  let (s1c, cs) ← plus lower cs; let s1 := String.ofList s1c
  guard (addrSpaces.contains s1)
  lit " " cs >>= matchValOp (fun op => valLoc op s1 s1)

def valAt (cs : List Char) : Option ValMatch := do
  let cs ← lit "Invalid " cs
  matchValOp valTail cs <|> valSpaceOp cs

def valMatches (m : String) : List ValMatch :=
  let rec go : Nat → List Char → List ValMatch
    | 0, _ | _, [] => []
    | f + 1, c :: rest => match valAt (c :: rest) with
      | some v => v :: go f v.rest | none => go f rest
  go (m.length + 1) m.toList

def functionOf (m : String) : Option String :=
  let stageFn (suffix : String) (cs : List Char) := stageNames.findSome? fun st => lit (st ++ suffix) cs
  let quoted (cs : List Char) : Option String := do
    let (name, cs) ← plus (· != '"') cs; let _ ← lit "\"" cs; pure (String.ofList name)
  let at? (cs : List Char) : Option String := do
    let cs ← (lit "executing " cs <|> lit "used in " cs) >>= stageFn " function"
    lit " \"" ((lit ":" cs).getD cs) >>= quoted
  let lineFn (cs : List Char) : Option String := stageFn " function: \"" cs >>= quoted
  let rec go : List Char → Option String
    | [] => none | c :: cs => at? (c :: cs) <|> go cs
  let rec goLines (atStart : Bool) : List Char → Option String
    | [] => none | c :: cs => (if atStart then lineFn (c :: cs) else none) <|> goLines (c == '\n') cs
  go m.toList <|> goLines true m.toList

def hasTensorAlign (m : String) : Bool :=
  let rec find : List Char → Bool
    | [] => false
    | c :: ys => match lit " is not aligned to " (c :: ys) >>= plus Char.isDigit with
      | some (_, tail) => (lit " byte" tail).isSome | none => find ys
  let rec go : List Char → Bool
    | [] => false
    | c :: cs => ((lit "Tensor " (c :: cs)).any fun rest => find (rest.takeWhile (· != '\n'))) || go cs
  go m.toList

def parseValidation (msgs : List String) : List Report := Id.run do
  let mut out : Array Report := #[]; let mut seen : List String := []; let mut last : List Nat := []
  for m in msgs do
    if startsWith m "* frame #" then
      for i in last do out := out.modify i fun v => { v with frame := v.frame <|> some m }
      last := []; continue
    last := []
    let fn := functionOf m
    let fnKey := (fn.map ("\x02" ++ ·)).getD "\x01"
    if (stageNames.any fun st => contains m s!"Stack Overflow executing {st} function") && !seen.contains "stack" then
      seen := "stack" :: seen; out := out.push ⟨"stack", "", none, none, fn, none⟩
    if hasTensorAlign m then
      let key := "tensor-align\x00" ++ fnKey
      if !seen.contains key then
        seen := key :: seen; out := out.push ⟨"tensor-align", "tensor", none, none, fn, none⟩
        last := last ++ [out.size - 1]
    for v in valMatches m do
      let key := v.op ++ "\x00" ++ v.space1 ++ "\x00" ++ (v.offset <|> v.address).getD "" ++ "\x00" ++ fnKey
      if seen.contains key then continue
      seen := key :: seen
      out := out.push ⟨v.op, v.space, v.offset.map (digitsVal ·.toList), v.address, fn, none⟩
      last := last ++ [out.size - 1]
  return out.toList

def findingKind (op : String) : String :=
  if op == "stack" then "stack-overflow"
  else if op == "tensor-align" then "misaligned"
  else if op == "store" then "oob-write"
  else if op == "load" || startsWith op "atomic" then "oob-read"
  else "gpu-validation"

def unparsed : Report := ⟨"?", "?", none, none, none, none⟩
def about (r : Report) (kernel : String) : Bool := r.function.all (· == kernel)

def validationTier (exact late sure : Bool) (mayFormPointers : Option Bool) (kernel : String)
    (r : Report) : String :=
  if GPU_VALIDATION_KINDS.contains (findingKind r.op) && exact && about r kernel && !late &&
      !(r.address.isSome && mayFormPointers != some false) && sure then CONFIRMED
  else SUSPECT

def nondetTier (exact plainOk : Bool) (atomics : Option Bool) (differs fixups oob : Bool) : Option String :=
  if exact && plainOk && atomics == some false && differs then
    some (if fixups || oob then SUSPECT else CONFIRMED)
  else none

/-! ## Theorems -/

theorem validation_confirmed {exact late sure : Bool} {mfp : Option Bool} {kernel : String}
    {r : Report} (h : validationTier exact late sure mfp kernel r = CONFIRMED) :
    findingKind r.op ∈ GPU_VALIDATION_KINDS ∧ exact ∧ (r.function = none ∨ r.function = some kernel) ∧ !late ∧
      sure ∧ (r.address = none ∨ mfp = some false) := by
  unfold validationTier about at h
  cases hf : r.function <;> cases ha : r.address <;> simp_all [SUSPECT, CONFIRMED]

theorem nondet_confirmed {exact plainOk differs fixups oob : Bool} {atomics : Option Bool}
    (h : nondetTier exact plainOk atomics differs fixups oob = some CONFIRMED) :
    exact ∧ plainOk ∧ atomics = some false ∧ differs ∧ !fixups ∧ !oob := by
  unfold nondetTier at h; grind [SUSPECT, CONFIRMED]

end AIRLean.Verdict
