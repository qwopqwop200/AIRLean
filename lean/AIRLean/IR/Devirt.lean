import Std.Data.HashMap

/-!
# Calls through recorded visible function tables made direct

The kernel's AIR reads an entry with `air.get_function_pointer_visible_function_table(table,
index)` and calls the pointer it returns. The recorder writes the table bound at each buffer
index with its size and the function set at each entry (`function_tables` on the dispatch line,
docs/recording-format.md). `devirtualize` turns each such call of the kernel into a `switch` on
the index with one direct call per set entry, so the evaluators run it as ordinary code: an
inexact index taints the branch as any other branch on it. An index out of the table or an entry
never set goes to a call of `STOP`, which no library defines: the run stops there ("cannot
check"), as at any unknown external call (`cases_iff`: the switch sends index `k` to the entry
the recording set at `k` and nowhere else).

Only the pattern the compiler emits is taken: the entry read in the kernel itself from a table
parameter, its pointer used only by bitcasts that are used only as callees. Any other use (a
pointer stored, compared, passed on, a table read in another function) is left as it is: an
indirect call, at which every evaluator stops ("cannot check").

It is a text rewrite, line for line the former Python (`tests/tables_ref.py`, compared in
`tests/symb/test_devirt.py`), so the lines of the rewritten module, and of findings in it, are those
the Python wrote. One difference: the label of the block a call splits is matched literally in
the phis that name it (the Python put it in a regular expression unescaped, where a `.` matched
any character). Name characters are ASCII (`\w` of the Python also took other letters). It runs
before `metal-link` (`airlean/engine/pipeline.py`, `link_visible`), which joins the called functions;
`checkCalled` then checks that each is defined in the linked text with the call's type.
-/

namespace AIRLean.IR.Devirt

abbrev A := Array Char

def GET : String := "air.get_function_pointer_visible_function_table"
def STOP : String := "airlean.function_table_entry_not_set"

def isWs (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '\x0b' || c == '\x0c'
/-- `[\w.$]`. -/
def nameC (c : Char) : Bool := c.isAlphanum || c == '_' || c == '.' || c == '$'
/-- `[\w.$-]`, a label. -/
def labelC (c : Char) : Bool := nameC c || c == '-'
/-- `[\w%.$-]`, the index operand. -/
def idxC (c : Char) : Bool := nameC c || c == '%' || c == '-'

def chars (s : String) : A := s.toList.toArray
def ofA (a : A) : String := String.ofList a.toList
def sub {α} (a : Array α) (i j : Nat) : Array α := a.extract i j

/-- Does `n` occur in `h` at `k`? -/
def at? (h n : A) (k : Nat) : Bool := Id.run do
  if k + n.size > h.size then return false
  for j in [0:n.size] do
    if h[k + j]! != n[j]! then return false
  return true

/-- The first `k ≥ i` where `n` occurs in `h`. -/
def find? (h n : A) (i : Nat := 0) : Option Nat :=
  (List.range' i (h.size + 1 - i)).find? (at? h n ·)

/-- The last `k ≥ i` where `n` occurs in `h`. -/
def findLast? (h n : A) (i : Nat := 0) : Option Nat :=
  (List.range' i (h.size + 1 - i)).reverse.find? (at? h n ·)

def contains (h n : String) : Bool := (find? (chars h) (chars n)).isSome

/-- The end of the run of `p` characters from `i`. -/
def run (a : A) (p : Char → Bool) (i : Nat) : Nat := Id.run do
  let mut k := i
  while h : k < a.size do
    if p a[k] then k := k + 1 else break
  return k

def strip (a : A) : A := Id.run do
  let i := run a isWs 0
  let mut j := a.size
  while j > i && isWs a[j - 1]! do j := j - 1
  return sub a i j

def rstrip (a : A) : A := Id.run do
  let mut j := a.size
  while j > 0 && isWs a[j - 1]! do j := j - 1
  return sub a 0 j

/-- Python's `s.split()`: the runs of non-space characters. -/
def words (a : A) : List A := Id.run do
  let mut out : Array A := #[]
  let mut i := 0
  while i < a.size do
    let s := run a isWs i
    let e := run a (!isWs ·) s
    if e > s then out := out.push (sub a s e)
    i := if e > s then e else s + 1
  return out.toList

/-- `s` split at the commas outside brackets, each part stripped (an empty last part left out). -/
def splitTop (s : A) : List A := Id.run do
  let mut out : Array A := #[]
  let mut depth : Int := 0
  let mut cur : A := #[]
  for ch in s do
    if "([{<".toList.contains ch then depth := depth + 1
    else if ")]}>".toList.contains ch then depth := depth - 1
    if ch == ',' && depth == 0 then
      out := out.push (strip cur)
      cur := #[]
    else cur := cur.push ch
  let last := strip cur
  if !last.isEmpty then out := out.push last
  return out.toList

/-- `s` split at every `sep`. -/
def splitOn (s sep : A) : List A := Id.run do
  let mut out : Array A := #[]
  let mut i := 0
  let mut k := 0
  while k + sep.size ≤ s.size do
    if at? s sep k then
      out := out.push (sub s i k)
      k := k + sep.size
      i := k
    else k := k + 1
  return (out.push (sub s i s.size)).toList

/-- (return type, parameter types) of a function pointer type `RET (P, ...)*`. -/
def fnType (ptrTy : A) : Except String (A × List A) := do
  let err := s!"function table call through {ofA ptrTy}"
  let t := strip ptrTy
  if !(t.size ≥ 2 && t[t.size - 2]! == ')' && t[t.size - 1]! == '*') then throw err
  let t := t.pop
  let mut depth : Int := 0
  for k in [0:t.size] do
    let i := t.size - 1 - k
    if t[i]! == ')' then depth := depth + 1
    if t[i]! == '(' then depth := depth - 1
    if depth == 0 then return (strip (sub t 0 i), splitTop (sub t (i + 1) (t.size - 1)))
  throw err

/-- The parameter texts of a `define` line. -/
def params (line : A) : List A :=
  let at_ := (find? line #['@']).getD 0
  let open_ := (find? line #['('] at_).getD line.size
  let body := sub line (open_ + 1) line.size
  Id.run do
    let mut depth : Int := 1
    let mut stop := 0
    for i in [0:body.size] do
      if body[i]! == '(' then depth := depth + 1
      if body[i]! == ')' then depth := depth - 1
      if depth == 0 then
        stop := i
        break
    return splitTop (sub body 0 stop)

/-- The name after the first `@` of a line that starts with `kw` (`define ` or `declare `), when it
is a `[\w.$]+` name followed by `(`. -/
def headName? (line : A) (kw : String) : Option A := do
  guard (at? line (chars kw) 0)
  let a ← find? line #['@']
  let e := run line nameC (a + 1)
  guard (e > a + 1 && line[e]? == some '(')
  return sub line (a + 1) e

/-- A line `!N = (distinct )?!{BODY}`: `(!N, BODY)`. -/
def mdLine? (l : A) : Option (A × A) := do
  guard (l[0]? == some '!')
  let d := run l Char.isDigit 1
  guard (d > 1 && at? l (chars " = ") d)
  let i := d + 3
  let i := if at? l (chars "distinct ") i then i + 9 else i
  guard (at? l (chars "!{") i && l.size ≥ i + 3 && l[l.size - 1]! == '}')
  return (sub l 0 d, sub l (i + 2) (l.size - 1))

/-- Parameter name -> (buffer index, metadata node) of the kernel's visible function table
parameters, from its `!air.kernel` metadata. -/
def kernelTables (lines : Array A) (kernel : String) (ps : List A) : List (A × Nat × A) := Id.run do
  let mut md : Std.HashMap String A := {}
  for l in lines do
    if let some (k, v) := mdLine? l then md := md.insert (ofA k) v
  let get (k : A) : A := (md.get? (ofA (strip k))).getD #[]
  let head := chars "!air.kernel = !{"
  let some kl := lines.find? fun l => at? l head 0 && l.size ≥ head.size + 1 && l[l.size - 1]! == '}'
    | return []
  let suffix := chars ("@" ++ kernel)
  for node in splitOn (sub kl head.size (kl.size - 1)) (chars ", ") do
    let parts := splitTop (get node)
    let p0 := parts.headD #[]
    if parts.length < 3 || !(p0.size ≥ suffix.size && at? p0 suffix (p0.size - suffix.size)) then
      continue
    let mut out : List (A × Nat × A) := []
    for arg in splitTop (get (parts[2]!)) do
      let t := get arg
      let pre := chars "i32 "
      if !at? t pre 0 then continue
      let d := run t Char.isDigit pre.size
      let mid := chars ", !\"air.visible_function_table\", !\"air.location_index\", i32 "
      if d == pre.size || !at? t mid d then continue
      let d2 := run t Char.isDigit (d + mid.size)
      if d2 == d + mid.size || t[d2]? != some ',' then continue
      let i := (ofA (sub t pre.size d)).toNat!
      let loc := (ofA (sub t (d + mid.size) d2)).toNat!
      if h : i < ps.length then
        if let some nm := (words ps[i]).getLast? then
          out := out.filter (·.1 != nm) ++ [(nm, loc, strip arg)]
    return out
  return []

/-- Strip a trailing LLVM `; ...` comment (outside `"..."` strings). -/
def stripComment (l : A) : A := Id.run do
  let mut inStr := false
  for i in [0:l.size] do
    let c := l[i]!
    if c == '"' then inStr := !inStr
    else if c == ';' && !inStr then return sub l 0 i
  return l

/-- The lines of `body` where `name` occurs not followed by a `[\w.$]` character. -/
def occurs (line name : A) : Nat :=
  let line := stripComment line
  (List.range (line.size + 1)).countP fun k =>
    at? line name k && !((line[k + name.size]?).map nameC).getD false

def uses (body : Array A) (name : A) : List Nat :=
  (List.range body.size).filter fun j => occurs body[j]! name > 0

/-- `\s*(%[\w.$]+) = ` at the start of `l`: the name and where the rest starts. -/
def assign? (l : A) : Option (A × Nat) := do
  let s := run l isWs 0
  guard (l[s]? == some '%')
  let e := run l nameC (s + 1)
  guard (e > s + 1 && at? l (chars " = ") e)
  return (sub l s e, e + 3)

/-- A get call `%x = (tail )?call i8* @GET(... %t, i32 IDX)`: (x, t, IDX). -/
def getCall? (l : A) : Option (A × A × A) := do
  let (x, i) ← assign? l
  let i := if at? l (chars "tail ") i then i + 5 else i
  let c := chars s!"call i8* @{GET}("
  guard (at? l c i)
  let q := i + c.size
  (List.range' q (l.size + 1 - q)).firstM fun k => do
    guard (l[k]? == some '%')
    let e := run l nameC (k + 1)
    guard (e > k + 1 && at? l (chars ", i32 ") e)
    let f := run l idxC (e + 6)
    guard (f > e + 6 && l[f]? == some ')')
    return (x, sub l k e, sub l (e + 6) f)

/-- `\s*(%[\w.$]+) = bitcast i8* X to (.*\)\*)$`: the cast's name. -/
def castOf? (l x : A) : Option A := do
  let l := rstrip (stripComment l)
  let (y, i) ← assign? l
  let pre := chars "bitcast i8* " ++ x ++ chars " to "
  guard (at? l pre i && l.size ≥ i + pre.size + 2 && l[l.size - 2]! == ')' && l[l.size - 1]! == '*')
  return y

/-- `\s*(%[\w.$]+ = )?(tail |notail )?call .*?Y\(`. -/
def callsThrough (l y : A) : Bool := Id.run do
  let l := stripComment l
  let mut i := run l isWs 0
  if l[i]? == some '%' then
    match assign? l with
    | some (_, j) => i := j
    | none => return false
  if at? l (chars "tail ") i then i := i + 5
  else if at? l (chars "notail ") i then i := i + 7
  if !at? l (chars "call ") i then return false
  return (find? l (y.push '(') (i + 5)).isSome

/-- The get call at `gi` when the pointer it returns is used only by bitcasts used only as
callees: ({cast name: its line}, [(call line, cast name)]). -/
def site? (body : Array A) (gi : Nat) (x : A) : Option (List (A × Nat) × List (Nat × A)) := do
  let mut casts : List (A × Nat) := []
  for j in uses body x do
    if j == gi then continue
    let y ← castOf? body[j]! x
    casts := if casts.any (·.1 == y) then casts.map fun (n, k) => if n == y then (n, j) else (n, k)
      else casts ++ [(y, j)]
  let mut calls : List (Nat × A) := []
  for (y, j0) in casts do
    for j in uses body y do
      if j == j0 then continue
      if !callsThrough body[j]! y || occurs body[j]! y != 1 then failure
      calls := calls ++ [(j, y)]
  guard !calls.isEmpty
  return (casts, calls)

/-- The cases a switch over the table `entries` has: (index, entry) of each entry set. -/
def cases (entries : List (Option String)) : List (Nat × String) :=
  entries.zipIdx.filterMap fun (e, k) => e.map (k, ·)

/-- `[ X, %L ]` in a phi line made `[ X, %P.join ]` (the block `L` was split). -/
def relabel (l lab tgt : A) : A := Id.run do
  let suffix := chars ", %" ++ lab ++ chars " ]"
  let mut out : A := #[]
  let mut pos := 0
  let mut k := 0
  while k < l.size do
    if at? l (chars "[ ") k then
      if let some r := find? l #[']'] (k + 2) then
        if r + 1 ≥ k + 2 + suffix.size && at? l suffix (r + 1 - suffix.size) then
          out := out ++ sub l pos (r + 1 - suffix.size) ++ chars ", %" ++ tgt ++ chars " ]"
          pos := r + 1
          k := r + 1
          continue
    k := k + 1
  return out ++ sub l pos l.size

/-- `body` with the call at `ci` through `callee` split into a switch on `index` over the set
`entries`, each a direct call. `entry`: the entry block's implicit label. -/
def direct (body : Array A) (ci : Nat) (callee index : A) (entries : List (Option String))
    (ret : A) (n : Nat) (entry : A) : Except String (Array A) := do
  let line := stripComment body[ci]!
  let open_ := callee.push '('
  let ind := sub line 0 (run line isWs 0)
  let (res, hs) := match assign? line with
    | some (r, i) => if (findLast? line open_ i).isSome then (r, i) else (#[], ind.size)
    | none => (#[], ind.size)
  let some c := findLast? line open_ hs | throw "a function table call the rewrite cannot read"
  let head := sub line hs c
  let tail := sub line (c + open_.size) line.size
  let p := s!"vft{n}"
  let cs := cases entries
  if !res.isEmpty && cs.isEmpty then throw "a visible function table call with no entry set"
  let mut label := entry
  for k in [0:ci + 1] do
    let l := body[ci - k]!
    let e := run l labelC 0
    if e > 0 && l[e]? == some ':' then
      label := sub l 0 e
      break
  let r := ofA res
  let mut new : Array String := #[s!"  switch i32 {ofA index}, label %{p}.unset [ "
    ++ " ".intercalate (cs.map fun (k, _) => s!"i32 {k}, label %{p}.c{k}") ++ " ]"]
  for (k, e) in cs do
    new := new ++ #[s!"{p}.c{k}:",
      ofA ind ++ (if res.isEmpty then "" else s!"%{p}.r{k} = ") ++ ofA head ++ s!"@{e}(" ++ ofA tail,
      s!"  br label %{p}.join"]
  new := new ++ #[s!"{p}.unset:", s!"  call void @{STOP}()", "  unreachable", s!"{p}.join:"]
  if !res.isEmpty && !cs.isEmpty then
    new := new.push (s!"  {r} = phi {ofA ret} " ++
      ", ".intercalate (cs.map fun (k, _) => s!"[ %{p}.r{k}, %{p}.c{k} ]"))
  let fix (l : A) : A := if contains (ofA l) " phi " then relabel l label (chars s!"{p}.join") else l
  return (sub body 0 ci).map fix ++ new.map chars ++ (sub body (ci + 1) body.size).map fix

/-- A recorded table: its buffer index and its entries (`none`: not set). -/
structure Table where
  index : Nat
  entries : List (Option String)

/-- Whether a `define` parameter has an explicit non-numeric `%name` (consumes no unnamed slot). -/
def isNamedParam (p : A) : Bool :=
  let t := strip p
  if t.size ≥ 3 && t[t.size - 1]! == '"' then
    match findLast? t (chars " %\"") with
    | some k => (find? t #['"'] (k + 3)) == some (t.size - 1)
    | none => false
  else
    let ws := words t
    match ws.getLast? with
    | some w =>
      ws.length ≥ 2 && w.size > 1 && w[0]! == '%' &&
        (w.toList.drop 1).all nameC && !(w.toList.drop 1).all Char.isDigit
    | none => false

/-- `(text, callees)`: `text` with the kernel's calls through the visible function tables made
direct, and (name, return type, parameter types) of each function it now calls; `text` unchanged
and no callee when there is nothing to rewrite. An error: the reason the launch is not analysed. -/
def devirtualize (text kernel : String) (tables : List Table) :
    Except String (String × Bool × List (String × String × List String)) := do
  let byIndex (i : Nat) : Option (List (Option String)) :=
    (tables.reverse.find? (·.index == i)).map (·.entries)
  let lines := (text.splitOn "\n").toArray.map chars
  let callLine := chars s!"@{kernel}("
  let some start := lines.findIdx? fun l => at? l (chars "define ") 0 && (find? l callLine).isSome
    | return (text, false, [])
  if !lines.any (fun l => (find? l (chars GET)).isSome) then return (text, false, [])
  let some stop := (List.range' start (lines.size - start)).find? (lines[·]! == #['}'])
    | throw "the kernel's body has no end"
  let ps := params lines[start]!
  let tparams := kernelTables lines kernel ps
  let mut body := sub lines (start + 1) stop
  let entry := chars (toString (ps.countP (!isNamedParam ·)))
  let mut callees : List (String × String × List String) := []
  let mut n := 0
  for _ in [0:body.size + 1] do
    let mut found := none
    for i in [0:body.size] do
      let some (x, t, idx) := getCall? body[i]! | continue
      let some (_, loc, _) := tparams.find? (·.1 == t) | continue
      let some entries := byIndex loc | continue
      if let some (casts, calls) := site? body i x then
        found := some (i, casts, calls, idx, entries)
        break
    let some (gi, casts, calls, idx, entries) := found | break
    let g := body[gi]!
    body := body.set! gi (sub g 0 ((find? g #['=']).getD g.size) ++ chars "= bitcast i8* null to i8*")
    let sorted := calls.toArray.qsort (fun a b => a.1 > b.1 || (a.1 == b.1 && decide (ofA a.2 > ofA b.2)))
    let castLines : List (A × A) := casts.map fun (y, castAt) => (y, rstrip (stripComment body[castAt]!))
    for (ci, y) in sorted do
      let some (_, cl) := castLines.find? (·.1 == y)
        | throw "a function table call the rewrite cannot read"
      let some to := find? cl (chars " to ") | throw "a function table call the rewrite cannot read"
      let (ret, pts) ← fnType (sub cl (to + 4) cl.size)
      body ← direct body ci y idx entries ret n entry
      n := n + 1
      let ty := (ofA ret, pts.map ofA)
      for e in entries.filterMap id do
        match callees.find? (·.1 == e) with
        | some (_, t) => if t != ty then throw s!"{e} is called with two types through function tables"
        | none => callees := callees ++ [(e, ty)]
  if n == 0 then return (text, false, [])
  let mut out := lines
  for (name, _, node) in tparams do
    if (uses body name).isEmpty then
      let pre := node ++ chars " = "
      let flag := chars ", !\"air.visible_function_table\""
      out := out.map fun l =>
        if at? l pre 0 then
          (splitOn l flag).foldl (fun (acc, first) part =>
            (if first then part else acc ++ flag ++ chars ", !\"air.arg_unused\"" ++ part, false))
            (#[], true) |>.1
        else l
  let defined := lines.filterMap (headName? · "define ") |>.map ofA
  let declared := lines.filterMap (headName? · "declare ") |>.map ofA
  let mut decls : Array String := #["", s!"declare void @{STOP}()"]
  for (name, ret, pts) in callees.toArray.qsort (fun a b => decide (a.1 < b.1)) do
    if !defined.contains name && !declared.contains name then
      decls := decls.push s!"declare {ret} @{name}({", ".intercalate pts})"
  let all := (sub out 0 (start + 1)).map ofA ++ body.map ofA ++ #[ofA out[stop]!] ++ decls
    ++ (sub out (stop + 1) out.size).map ofA
  return ("\n".intercalate all.toList, true, callees)

/-- An error unless each function a function table call now calls (name, return type, parameter
types) is defined in `text` (the linked module) with that type. -/
def checkCalled (text : String) (called : List (String × String × List String)) : Except String Unit := do
  let lines := (text.splitOn "\n").toArray.map chars
  for (n, ret, pts) in called do
    let some l := lines.find? fun l => headName? l "define " == some (chars n)
      | throw s!"function table entry {n} is not defined in the linked AIR"
    let a := (find? l #['@']).getD 0
    let g1 := sub l 7 a
    let r := chars ret
    let retOk := (rstrip g1).size ≥ r.size + 1 && at? (rstrip g1) (#[' '] ++ r) ((rstrip g1).size - r.size - 1)
      || strip g1 == r
    let got := params l
    let paramOk (t g : A) : Bool :=
      at? g t 0 && (g.size == t.size ||
        (g[t.size]! == ' ' && !at? g (chars "addrspace") (t.size + 1) &&
          g[t.size + 1]? != some '*' && g[t.size + 1]? != some '('))
    if !retOk || got.length != pts.length || (pts.zip got).any (fun (t, g) => !paramOk (chars t) g) then
      throw s!"function table entry {n} has another type than the call's"

/-! ## What the switch does -/

/-- The switch sends index `k` to entry `e` exactly when the recording set entry `k` to `e`. -/
theorem cases_iff (entries : List (Option String)) (k : Nat) (e : String) :
    (k, e) ∈ cases entries ↔ entries[k]? = some (some e) := by
  unfold cases
  simp only [List.mem_filterMap, Option.map_eq_some_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨o, j⟩, hm, e', he, rfl, rfl⟩
    rw [List.mem_zipIdx_iff_getElem?] at hm
    subst he
    simpa using hm
  · intro h
    exact ⟨(some e, k), List.mem_zipIdx_iff_getElem?.mpr (by simpa using h), e, rfl, rfl, rfl⟩

end AIRLean.IR.Devirt
