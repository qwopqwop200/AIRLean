import Std.Data.HashMap

/-!
# Calls through recorded visible function tables made direct
-/

namespace AIRLean.IR.Devirt

abbrev A := Array Char
def GET : String := "air.get_function_pointer_visible_function_table"
def STOP : String := "airlean.function_table_entry_not_set"

def isWs (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '\x0b' || c == '\x0c'
def nameC (c : Char) : Bool := c.isAlphanum || c == '_' || c == '.' || c == '$'
def labelC (c : Char) : Bool := nameC c || c == '-'
def idxC (c : Char) : Bool := nameC c || c == '%' || c == '-'

def chars (s : String) : A := s.toList.toArray
def ofA (a : A) : String := String.ofList a.toList
def sub {α} (a : Array α) (i j : Nat) : Array α := a.extract i j

def at? (h n : A) (k : Nat) : Bool := Id.run do
  if k + n.size > h.size then return false
  for j in [0:n.size] do if h[k + j]! != n[j]! then return false
  return true

def find? (h n : A) (i : Nat := 0) : Option Nat :=
  (List.range' i (h.size + 1 - i)).find? (at? h n ·)

def findLast? (h n : A) (i : Nat := 0) : Option Nat :=
  (List.range' i (h.size + 1 - i)).reverse.find? (at? h n ·)

def run (a : A) (p : Char → Bool) (i : Nat) : Nat := Id.run do
  let mut k := i
  while h : k < a.size do if p a[k] then k := k + 1 else break
  return k

def rstrip (a : A) : A := Id.run do
  let mut j := a.size
  while j > 0 && isWs a[j - 1]! do j := j - 1
  return sub a 0 j

def strip (a : A) : A := let r := rstrip a; sub r (run r isWs 0) r.size

def words (a : A) : List A := Id.run do
  let mut out : Array A := #[]; let mut i := 0
  while i < a.size do
    let s := run a isWs i; let e := run a (!isWs ·) s
    if e > s then out := out.push (sub a s e)
    i := if e > s then e else s + 1
  return out.toList

def splitTop (s : A) : List A := Id.run do
  let mut out : Array A := #[]; let mut depth : Int := 0; let mut cur : A := #[]
  for ch in s do
    if "([{<".toList.contains ch then depth := depth + 1
    else if ")]}>".toList.contains ch then depth := depth - 1
    if ch == ',' && depth == 0 then out := out.push (strip cur); cur := #[]
    else cur := cur.push ch
  let last := strip cur
  if !last.isEmpty then out := out.push last
  return out.toList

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

def params (line : A) : List A :=
  let at_ := (find? line #['@']).getD 0
  let open_ := (find? line #['('] at_).getD line.size
  let body := sub line (open_ + 1) line.size
  Id.run do
    let mut depth : Int := 1; let mut stop := 0
    for i in [0:body.size] do
      if body[i]! == '(' then depth := depth + 1
      if body[i]! == ')' then depth := depth - 1
      if depth == 0 then stop := i; break
    return splitTop (sub body 0 stop)

def headName? (line : A) (kw : String) : Option A := do
  guard (at? line (chars kw) 0)
  let a ← find? line #['@']
  let e := run line nameC (a + 1)
  guard (e > a + 1 && line[e]? == some '(')
  return sub line (a + 1) e

def mdLine? (l : A) : Option (A × A) := do
  guard (l[0]? == some '!')
  let d := run l Char.isDigit 1
  guard (d > 1 && at? l (chars " = ") d)
  let i := d + 3
  let i := if at? l (chars "distinct ") i then i + 9 else i
  guard (at? l (chars "!{") i && l.size ≥ i + 3 && l[l.size - 1]! == '}')
  return (sub l 0 d, sub l (i + 2) (l.size - 1))

def kernelTables (lines : Array A) (kernel : String) (ps : List A) : List (A × Nat × A) := Id.run do
  let mut md : Std.HashMap String A := {}
  for l in lines do if let some (k, v) := mdLine? l then md := md.insert (ofA k) v
  let get (k : A) : A := (md.get? (ofA (strip k))).getD #[]
  let entryHeads :=
    ["!air.kernel = !{", "!air.vertex = !{", "!air.fragment = !{", "!air.mesh = !{", "!air.object = !{"].map chars
  let suffix := chars ("@" ++ kernel)
  for head in entryHeads do
    for kl in lines do
      if !(at? kl head 0 && kl.size ≥ head.size + 1 && kl[kl.size - 1]! == '}') then continue
      for node in ((ofA (sub kl head.size (kl.size - 1))).splitOn ", ").map chars do
        let parts := splitTop (get node); let p0 := parts.headD #[]
        if parts.length < 3 || !(p0.size ≥ suffix.size && at? p0 suffix (p0.size - suffix.size)) then continue
        let mut out : List (A × Nat × A) := []
        for arg in splitTop (get (parts[2]!)) do
          let t := get arg; let pre := chars "i32 "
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

def stripComment (l : A) : A := Id.run do
  let mut inStr := false
  for i in [0:l.size] do
    let c := l[i]!
    if c == '"' then inStr := !inStr else if c == ';' && !inStr then return sub l 0 i
  return l

def occurs (line name : A) : Nat :=
  let line := stripComment line
  (List.range (line.size + 1)).countP fun k => at? line name k && !((line[k + name.size]?).map nameC).getD false

def uses (body : Array A) (name : A) : List Nat :=
  (List.range body.size).filter fun j => occurs body[j]! name > 0

def assign? (l : A) : Option (A × Nat) := do
  let s := run l isWs 0; guard (l[s]? == some '%')
  let e := run l nameC (s + 1); guard (e > s + 1 && at? l (chars " = ") e)
  return (sub l s e, e + 3)

def getCall? (l : A) : Option (A × A × A) := do
  let (x, i) ← assign? l
  let i := if at? l (chars "tail ") i then i + 5 else i
  let c := chars s!"call i8* @{GET}("
  guard (at? l c i)
  let q := i + c.size
  (List.range' q (l.size + 1 - q)).firstM fun k => do
    guard (l[k]? == some '%')
    let e := run l nameC (k + 1); guard (e > k + 1 && at? l (chars ", i32 ") e)
    let f := run l idxC (e + 6); guard (f > e + 6 && l[f]? == some ')')
    return (x, sub l k e, sub l (e + 6) f)

def castOf? (l x : A) : Option A := do
  let l := rstrip (stripComment l); let (y, i) ← assign? l
  let pre := chars "bitcast i8* " ++ x ++ chars " to "
  guard (at? l pre i && l.size ≥ i + pre.size + 2 && l[l.size - 2]! == ')' && l[l.size - 1]! == '*')
  return y

def callsThrough (l y : A) : Bool := Id.run do
  let l := stripComment l; let mut i := run l isWs 0
  if l[i]? == some '%' then
    match assign? l with | some (_, j) => i := j | none => return false
  if at? l (chars "tail ") i then i := i + 5
  else if at? l (chars "notail ") i then i := i + 7
  return at? l (chars "call ") i && (find? l (y.push '(') (i + 5)).isSome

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

def cases (entries : List (Option String)) : List (Nat × String) :=
  entries.zipIdx.filterMap fun (e, k) => e.map (k, ·)

def relabel (l lab tgt : A) : A := Id.run do
  let suffix := chars ", %" ++ lab ++ chars " ]"
  let mut out : A := #[]; let mut pos := 0; let mut k := 0
  while k < l.size do
    if at? l (chars "[ ") k then
      if let some r := find? l #[']'] (k + 2) then
        if r + 1 ≥ k + 2 + suffix.size && at? l suffix (r + 1 - suffix.size) then
          out := out ++ sub l pos (r + 1 - suffix.size) ++ chars ", %" ++ tgt ++ chars " ]"
          pos := r + 1; k := r + 1; continue
    k := k + 1
  return out ++ sub l pos l.size

def direct (body : Array A) (ci : Nat) (callee index : A) (entries : List (Option String))
    (ret : A) (n : Nat) (entry : A) : Except String (Array A) := do
  let line := stripComment body[ci]!; let open_ := callee.push '('
  let ind := sub line 0 (run line isWs 0)
  let (res, hs) := match assign? line with
    | some (r, i) => if (findLast? line open_ i).isSome then (r, i) else (#[], ind.size)
    | none => (#[], ind.size)
  let some c := findLast? line open_ hs | throw "a function table call the rewrite cannot read"
  let head := sub line hs c; let tail := sub line (c + open_.size) line.size
  let p := s!"vft{n}"; let cs := cases entries
  if !res.isEmpty && cs.isEmpty then throw "a visible function table call with no entry set"
  let mut label := entry
  for k in [0:ci + 1] do
    let l := body[ci - k]!; let e := run l labelC 0
    if e > 0 && l[e]? == some ':' then label := sub l 0 e; break
  let mut new : Array String := #[s!"  switch i32 {ofA index}, label %{p}.unset [ "
    ++ " ".intercalate (cs.map fun (k, _) => s!"i32 {k}, label %{p}.c{k}") ++ " ]"]
  for (k, e) in cs do
    new := new ++ #[s!"{p}.c{k}:",
      ofA ind ++ (if res.isEmpty then "" else s!"%{p}.r{k} = ") ++ ofA head ++ s!"@{e}(" ++ ofA tail,
      s!"  br label %{p}.join"]
  new := new ++ #[s!"{p}.unset:", s!"  call void @{STOP}()", "  unreachable", s!"{p}.join:"]
  if !res.isEmpty && !cs.isEmpty then
    new := new.push (s!"  {ofA res} = phi {ofA ret} " ++ ", ".intercalate (cs.map fun (k, _) => s!"[ %{p}.r{k}, %{p}.c{k} ]"))
  let fix (l : A) : A := if (find? l (chars " phi ")).isSome then relabel l label (chars s!"{p}.join") else l
  return (sub body 0 ci).map fix ++ new.map chars ++ (sub body (ci + 1) body.size).map fix

structure Table where
  index : Nat
  entries : List (Option String)

def isNamedParam (p : A) : Bool :=
  let t := strip p
  if t.size ≥ 3 && t[t.size - 1]! == '"' then
    match findLast? t (chars " %\"") with
    | some k => (find? t #['"'] (k + 3)) == some (t.size - 1)
    | none => false
  else
    let ws := words t
    match ws.getLast? with
    | some w => ws.length ≥ 2 && w.size > 1 && w[0]! == '%' && (w.toList.drop 1).all nameC && !(w.toList.drop 1).all Char.isDigit
    | none => false

def devirtualize (text kernel : String) (tables : List Table) :
    Except String (String × Bool × List (String × String × List String)) := do
  let byIndex (i : Nat) := (tables.reverse.find? (·.index == i)).map (·.entries)
  let lines := (text.splitOn "\n").toArray.map chars
  let some start := lines.findIdx? fun l => at? l (chars "define ") 0 && (find? l (chars s!"@{kernel}(")).isSome
    | return (text, false, [])
  if !lines.any (fun l => (find? l (chars GET)).isSome) then return (text, false, [])
  let some stop := (List.range' start (lines.size - start)).find? (lines[·]! == #['}'])
    | throw "the kernel's body has no end"
  let ps := params lines[start]!; let tparams := kernelTables lines kernel ps
  let mut body := sub lines (start + 1) stop
  let entry := chars (toString (ps.countP (!isNamedParam ·)))
  let mut callees : List (String × String × List String) := []; let mut n := 0
  for _ in [0:body.size + 1] do
    let mut found := none
    for i in [0:body.size] do
      let some (x, t, idx) := getCall? body[i]! | continue
      let some (_, loc, _) := tparams.find? (·.1 == t) | continue
      let some entries := byIndex loc | continue
      if let some (casts, calls) := site? body i x then found := some (i, casts, calls, idx, entries); break
    let some (gi, casts, calls, idx, entries) := found | break
    let g := body[gi]!
    body := body.set! gi (sub g 0 ((find? g #['=']).getD g.size) ++ chars "= bitcast i8* null to i8*")
    let sorted := calls.toArray.qsort (fun a b => a.1 > b.1 || (a.1 == b.1 && decide (ofA a.2 > ofA b.2)))
    let castLines := casts.map fun (y, castAt) => (y, rstrip (stripComment body[castAt]!))
    for (ci, y) in sorted do
      let some (_, cl) := castLines.find? (·.1 == y) | throw "a function table call the rewrite cannot read"
      let some to := find? cl (chars " to ") | throw "a function table call the rewrite cannot read"
      let (ret, pts) ← fnType (sub cl (to + 4) cl.size)
      body ← direct body ci y idx entries ret n entry; n := n + 1
      let ty := (ofA ret, pts.map ofA)
      for e in entries.filterMap id do
        match callees.find? (·.1 == e) with
        | some (_, t) => if t != ty then throw s!"{e} is called with two types through function tables"
        | none => callees := callees ++ [(e, ty)]
  if n == 0 then return (text, false, [])
  let mut out := lines
  let flagStr := ", !\"air.visible_function_table\""
  for (name, _, node) in tparams do
    if (uses body name).isEmpty then
      let pre := node ++ chars " = "
      out := out.map fun l => if at? l pre 0 then chars ((ofA l).replace flagStr (flagStr ++ ", !\"air.arg_unused\"")) else l
  let defined := lines.filterMap (headName? · "define ") |>.map ofA
  let declared := lines.filterMap (headName? · "declare ") |>.map ofA
  let mut decls : Array String := #["", s!"declare void @{STOP}()"]
  for (name, ret, pts) in callees.toArray.qsort (fun a b => decide (a.1 < b.1)) do
    if !defined.contains name && !declared.contains name then decls := decls.push s!"declare {ret} @{name}({", ".intercalate pts})"
  let all := (sub out 0 (start + 1)).map ofA ++ body.map ofA ++ #[ofA out[stop]!] ++ decls ++ (sub out (stop + 1) out.size).map ofA
  return ("\n".intercalate all.toList, true, callees)

def checkCalled (text : String) (called : List (String × String × List String)) : Except String Unit := do
  let lines := (text.splitOn "\n").toArray.map chars
  for (n, ret, pts) in called do
    let some l := lines.find? fun l => headName? l "define " == some (chars n)
      | throw s!"function table entry {n} is not defined in the linked AIR"
    let g1 := sub l 7 ((find? l #['@']).getD 0); let r := chars ret
    let retOk := (rstrip g1).size ≥ r.size + 1 && at? (rstrip g1) (#[' '] ++ r) ((rstrip g1).size - r.size - 1) || strip g1 == r
    let got := params l
    let paramOk (t g : A) : Bool :=
      at? g t 0 && (g.size == t.size || (g[t.size]! == ' ' && !at? g (chars "addrspace") (t.size + 1) && g[t.size + 1]? != some '*' && g[t.size + 1]? != some '('))
    if !retOk || got.length != pts.length || (pts.zip got).any (fun (t, g) => !paramOk (chars t) g) then
      throw s!"function table entry {n} has another type than the call's"

private def fnHeadName? (line : A) (kw : String) : Option String := do
  guard (at? line (chars kw) 0)
  let a ← find? line #['@']
  if line[a + 1]? == some '"' then
    let q ← find? line #['"'] (a + 2)
    guard (line[q + 1]? == some '(')
    return ofA (sub line (a + 1) (q + 1))
  else
    let e := run line nameC (a + 1)
    guard (e > a + 1 && line[e]? == some '(')
    return ofA (sub line (a + 1) e)

private def lhsSplit? (line : A) (pfx : Char) : Option (String × String) := do
  guard (line[0]? == some pfx)
  let eq ← find? line (chars " = ") 1
  return (ofA (strip (sub line 0 eq)), ofA (strip (sub line (eq + 3) line.size)))

private def lhsKey? (line : A) (pfx : Char) : Option String :=
  (lhsSplit? line pfx).map (·.1)

private def attrKey? (line : A) : Option String := do
  guard (at? line (chars "attributes #") 0)
  let eq ← find? line (chars " = ") 12
  return ofA (strip (sub line 0 eq))

private def isClosingBraceLine (line : A) : Bool :=
  let s := strip line
  if s.isEmpty then false
  else if s[0]! != '}' then false
  else
    let rest := strip (sub s 1 s.size)
    rest.isEmpty || rest[0]! == ';'

private def isIdentChar (c : Char) : Bool :=
  nameC c || c == '-'

private def isNumericMetaKey (k : String) : Bool :=
  k.length ≥ 2 && k.startsWith "!" && ((k.drop 1).toString.all Char.isDigit)

private def isPrivateOrInternalRhs (rhs : String) : Bool :=
  let toks := rhs.splitOn " "
  toks.any fun t => t == "private" || t == "internal"

private def isPrivateOrInternalDefine (line : A) : Bool :=
  match find? line #['@'] with
  | some a =>
    let pre := ofA (sub line 0 a)
    (pre.splitOn " ").any fun t => t == "private" || t == "internal"
  | none => false

/-- Strip comments and trailing top-level `, !<md> ...` metadata attachments from an IR RHS/line. -/
private def stripTrailingMeta (s : String) : String := Id.run do
  let a := chars s
  let mut i := 0
  let mut inStr := false
  let mut depth : Nat := 0
  let mut cut := a.size
  while i < a.size do
    let c := a[i]!
    if c == '"' then
      inStr := !inStr
      i := i + 1
    else if !inStr && c == ';' then
      cut := i
      break
    else if !inStr then
      if c == '(' || c == '[' || c == '{' then depth := depth + 1; i := i + 1
      else if c == ')' || c == ']' || c == '}' then depth := depth - 1; i := i + 1
      else if depth == 0 && c == ',' then
        let mut j := i + 1
        while j < a.size && (a[j]! == ' ' || a[j]! == '\t') do j := j + 1
        if j < a.size && a[j]! == '!' then
          cut := i
          break
        i := i + 1
      else i := i + 1
    else i := i + 1
  return ofA (strip (sub a 0 cut))

private def normalizeFnBody (ls : Array A) : String :=
  "\n".intercalate (ls.toList.map fun l => stripTrailingMeta (ofA l))

private def isPrecededByLabel (l : A) (pos : Nat) : Bool := Id.run do
  let mut k := pos
  while k > 0 && (l[k - 1]! == ' ' || l[k - 1]! == '\t') do k := k - 1
  if k < 5 then return false
  let lbl := chars "label"
  if !at? l lbl (k - 5) then return false
  return k == 5 || !isIdentChar l[k - 6]!

private def readPctOrAtTok (l : A) (i : Nat) : Nat × String :=
  if i + 1 ≥ l.size then (i + 1, "")
  else if l[i + 1]! == '"' then
    match find? l #['"'] (i + 2) with
    | some q => (q + 1, ofA (sub l i (q + 1)))
    | none => (i + 1, "")
  else
    let e := run l isIdentChar (i + 1)
    if e > i + 1 then (e, ofA (sub l i e)) else (i + 1, "")

/-- Collect local SSA register names, parameter names, and block labels across `define` bodies. -/
private def collectLocalIds (lines : Array A) : Std.HashSet String := Id.run do
  let mut ids : Std.HashSet String := {}
  let mut inFn := false
  for l in lines do
    if fnHeadName? l "define " |>.isSome then
      inFn := true
      -- Extract named parameters from `define ... @name(T %p1, U %p2)`
      if let some atPos := find? l #['@'] then
        -- Skip quoted function name `@"..."` before locating parameter list `(`.
        let mut scanPos := atPos + 1
        if scanPos < l.size && l[scanPos]! == '"' then
          scanPos := scanPos + 1
          while scanPos < l.size && l[scanPos]! != '"' do scanPos := scanPos + 1
          if scanPos < l.size then scanPos := scanPos + 1
        if let some openP := find? l #['('] scanPos then
          let mut depth : Nat := 1
          let mut i := openP + 1
          let mut start := openP + 1
          let mut inStr := false
          let mut unnamedCount : Nat := 0
          let addParam (lo hi : Nat) (acc : Std.HashSet String × Nat) : Std.HashSet String × Nat :=
            let (sAcc, uCnt) := acc
            let seg := strip (sub l lo hi)
            if seg.isEmpty then (sAcc, uCnt)
            else Id.run do
              -- Find last `%...` token ending at `seg.size`
              let mut p := seg.size
              if seg[p - 1]! == '"' then
                -- Walk back to matching opening `"` preceded by `%`
                let mut q := p - 1
                while q > 0 && seg[q - 1]! != '"' do q := q - 1
                if q ≥ 2 && seg[q - 2]! == '%' then
                  let pre := strip (sub seg 0 (q - 2))
                  if !pre.isEmpty then return (sAcc.insert (ofA (sub seg (q - 2) p)), uCnt)
                return (sAcc, uCnt + 1)
              else
                let mut q := p
                while q > 0 && isIdentChar seg[q - 1]! do q := q - 1
                if q ≥ 1 && seg[q - 1]! == '%' then
                  let pre := strip (sub seg 0 (q - 1))
                  if !pre.isEmpty then
                    let tok := ofA (sub seg q p)
                    let uNext := if !tok.isEmpty && tok.all Char.isDigit then max uCnt (tok.toNat! + 1) else uCnt
                    return (sAcc.insert ("%" ++ tok), uNext)
                return (sAcc, uCnt + 1)
          while i < l.size && depth > 0 do
            let c := l[i]!
            if c == '"' then inStr := !inStr; i := i + 1
            else if !inStr then
              if c == '(' || c == '[' || c == '{' || c == '<' then depth := depth + 1; i := i + 1
              else if c == ')' || c == ']' || c == '}' || c == '>' then
                depth := depth - 1
                if depth == 0 then
                  let (ids', u') := addParam start i (ids, unnamedCount)
                  ids := ids'; unnamedCount := u'
                i := i + 1
              else if depth == 1 && c == ',' then
                let (ids', u') := addParam start i (ids, unnamedCount)
                ids := ids'; unnamedCount := u'
                start := i + 1; i := i + 1
              else i := i + 1
            else i := i + 1
          -- Implicit unnamed parameter indices `%0..%(k-1)` plus implicit entry block `%k`.
          for idx in [0 : unnamedCount + 1] do
            ids := ids.insert s!"%{idx}"
    else if inFn then
      if isClosingBraceLine l then
        inFn := false
      else
        let s := strip l
        if let some (k, _) := lhsSplit? s '%' then
          ids := ids.insert k
        else if !s.isEmpty && s[0]! != ';' then
          -- Check block label `name:` or `"name":`
          if s[0]! == '"' then
            if let some q := find? s #['"'] 1 then
              if s[q + 1]? == some ':' then
                ids := ids.insert ("%" ++ ofA (sub s 0 (q + 1)))
          else
            let e := run s isIdentChar 0
            if e > 0 && s[e]? == some ':' then
              ids := ids.insert ("%" ++ ofA (sub s 0 e))
        -- Also capture any `label %foo` reference inside the function body
        let mut i := 0
        let mut inStr := false
        while i < l.size do
          let c := l[i]!
          if c == '"' then inStr := !inStr; i := i + 1
          else if !inStr && c == ';' then break
          else if !inStr && c == '%' && isPrecededByLabel l i then
            let (e, tok) := readPctOrAtTok l i
            if !tok.isEmpty then ids := ids.insert tok
            i := e
          else i := i + 1
  return ids

private def makeLinkedAlias (pfx : Char) (modIdx : Nat) (origKey : String) : String :=
  let body := (origKey.drop 1).toString
  if body.startsWith "\"" && body.endsWith "\"" && body.length ≥ 2 then
    let inner := ((body.drop 1).dropEnd 1).toString
    s!"{pfx}\"__airlean_link_{modIdx}_{inner}\""
  else
    s!"{pfx}__airlean_link_{modIdx}_{body}"

/-- Scan `lines` (outside string literals and `;` comments) for maximum numeric `!N` and `#N` IDs. -/
private def scanMaxIds (lines : Array A) : Nat × Nat := Id.run do
  let mut maxMd : Nat := 0
  let mut maxAttr : Nat := 0
  for l in lines do
    let mut i := 0
    let mut inStr := false
    while i < l.size do
      let c := l[i]!
      if c == '"' then
        inStr := !inStr
        i := i + 1
      else if !inStr && c == ';' then
        break
      else if !inStr && (c == '!' || c == '#') then
        let prevOk := i == 0 || !isIdentChar l[i - 1]!
        if prevOk && i + 1 < l.size && l[i + 1]!.isDigit then
          let mut j := i + 1
          let mut n : Nat := 0
          while j < l.size && l[j]!.isDigit do
            n := n * 10 + (l[j]!.toNat - '0'.toNat)
            j := j + 1
          let nextOk := j ≥ l.size || !isIdentChar l[j]!
          if nextOk then
            if c == '!' then maxMd := max maxMd n else maxAttr := max maxAttr n
          i := j
        else
          i := i + 1
      else
        i := i + 1
  return (maxMd, maxAttr)

/-- Alpha-rename numeric `!N`/`#N` IDs by `(mdOffset, attrOffset)` and colliding `%type`/`@global`
identifiers on a single LLVM IR line, skipping string literals and `;` comments. -/
private def rewriteLinkedLine (l : A) (mdOffset attrOffset : Nat)
    (typeRenames globalRenames : Std.HashMap String String) : A × Nat × Nat := Id.run do
  let mut out : Array Char := Array.mkEmpty l.size
  let mut maxMd : Nat := 0
  let mut maxAttr : Nat := 0
  let mut i := 0
  let mut inStr := false
  while i < l.size do
    let c := l[i]!
    if c == '"' then
      inStr := !inStr
      out := out.push c
      i := i + 1
    else if !inStr && c == ';' then
      for k in [i:l.size] do out := out.push l[k]!
      break
    else if !inStr && (c == '!' || c == '#') then
      let prevOk := i == 0 || !isIdentChar l[i - 1]!
      if prevOk && i + 1 < l.size && l[i + 1]!.isDigit then
        let mut j := i + 1
        let mut n : Nat := 0
        while j < l.size && l[j]!.isDigit do
          n := n * 10 + (l[j]!.toNat - '0'.toNat)
          j := j + 1
        let nextOk := j ≥ l.size || !isIdentChar l[j]!
        if nextOk then
          let shifted := n + (if c == '!' then mdOffset else attrOffset)
          if c == '!' then maxMd := max maxMd shifted else maxAttr := max maxAttr shifted
          out := out.push c
          for ch in (toString shifted).toList do out := out.push ch
        else
          for k in [i:j] do out := out.push l[k]!
        i := j
      else
        out := out.push c
        i := i + 1
    else if !inStr && ((c == '%' && !typeRenames.isEmpty) || (c == '@' && !globalRenames.isEmpty)) then
      let prevOk := (i == 0 || !isIdentChar l[i - 1]!) && !(c == '%' && isPrecededByLabel l i)
      let renames := if c == '%' then typeRenames else globalRenames
      if prevOk && i + 1 < l.size then
        let (tokEnd, tok) := readPctOrAtTok l i
        if !tok.isEmpty then
          match renames.get? tok with
          | some rep =>
            for ch in rep.toList do out := out.push ch
            i := tokEnd
          | none =>
            for k in [i:tokEnd] do out := out.push l[k]!
            i := tokEnd
        else
          out := out.push c
          i := i + 1
      else
        out := out.push c
        i := i + 1
    else
      out := out.push c
      i := i + 1
  return (out, maxMd, maxAttr)

/-- Checked merge of linked AIR modules into `mainLl`: alpha-renames numeric `!N` metadata and
`#N` attribute groups, deduplicates identical `%type`/`@global` definitions, alpha-renames
colliding `%type` and `private`/`internal` `@global` definitions, strips `declare` lines
superseded by appended `define`s, and fails closed on conflicting external `@global` definitions. -/
def mergeLinkedAirChecked (mainLl : String) (linkedLls : List String) : Except String String := do
  if linkedLls.isEmpty then return mainLl
  let mainLines := (mainLl.splitOn "\n").toArray.map chars
  let mut defined : Std.HashMap String Bool := {}
  let mut defIsPriv : Std.HashMap String Bool := {}
  let mut defBodies : Std.HashMap String String := {}
  let mut declared : Std.HashMap String Bool := {}
  let mut types : Std.HashMap String String := {}
  let mut globals : Std.HashMap String String := {}
  let mut metas : Std.HashMap String Bool := {}
  let mut attrs : Std.HashMap String Bool := {}
  let mut mi := 0
  while mi < mainLines.size do
    let l := mainLines[mi]!
    if let some nm := fnHeadName? l "define " then
      let mut j := mi + 1
      while j < mainLines.size && !isClosingBraceLine mainLines[j]! do j := j + 1
      let stop := if j < mainLines.size then j else mainLines.size - 1
      defined := defined.insert nm true
      defIsPriv := defIsPriv.insert nm (isPrivateOrInternalDefine l)
      defBodies := defBodies.insert nm (normalizeFnBody (mainLines.extract mi (stop + 1)))
      mi := stop + 1
    else if let some nm := fnHeadName? l "declare " then declared := declared.insert nm true; mi := mi + 1
    else if let some (k, rhs) := lhsSplit? l '%' then types := types.insert k rhs; mi := mi + 1
    else if let some (k, rhs) := lhsSplit? l '@' then globals := globals.insert k rhs; mi := mi + 1
    else if let some k := lhsKey? l '!' then metas := metas.insert k true; mi := mi + 1
    else if let some k := attrKey? l then attrs := attrs.insert k true; mi := mi + 1
    else mi := mi + 1
  let (maxMd0, maxAttr0) := scanMaxIds mainLines
  let mut maxMd := maxMd0
  let mut maxAttr := maxAttr0
  let mut addedDefines : Std.HashMap String Bool := {}
  let mut extraTypes : Array String := #[]
  let mut extraGlobals : Array String := #[]
  let mut extraDefs : Array String := #[]
  let mut extraDecls : Array (String × String) := #[]
  let mut extraAttrs : Array String := #[]
  let mut extraMetas : Array String := #[]
  for (ll, modIdx) in linkedLls.zipIdx do
    let rawLs := (ll.splitOn "\n").toArray.map chars
    let mdOffset := maxMd + 1
    let attrOffset := maxAttr + 1
    -- Pass 1a: collect linked `%type`, `@global`, and `define` items.
    let mut linkedTypes : Array (String × String) := #[]
    let mut linkedGlobals : Array (String × String) := #[]
    let mut linkedFns : Array (String × Bool × Array A) := #[]
    let mut ri := 0
    while ri < rawLs.size do
      let l := rawLs[ri]!
      if let some nm := fnHeadName? l "define " then
        let mut j := ri + 1
        while j < rawLs.size && !isClosingBraceLine rawLs[j]! do j := j + 1
        let stop := if j < rawLs.size then j else rawLs.size - 1
        linkedFns := linkedFns.push (nm, isPrivateOrInternalDefine l, rawLs.extract ri (stop + 1))
        ri := stop + 1
      else if let some (k, rhs) := lhsSplit? l '%' then
        linkedTypes := linkedTypes.push (k, rhs); ri := ri + 1
      else if let some (k, rhs) := lhsSplit? l '@' then
        linkedGlobals := linkedGlobals.push (k, rhs); ri := ri + 1
      else ri := ri + 1
    -- Pass 1b: fixpoint-propagate transitive `%type` renames.
    let mut typeRenames : Std.HashMap String String := {}
    for _ in [0 : linkedTypes.size + 1] do
      let mut changed := false
      for (k, rhs) in linkedTypes do
        if typeRenames.contains k then continue
        let (rhs', _, _) := rewriteLinkedLine (chars rhs) 0 0 typeRenames {}
        if let some mainRhs := types.get? k then
          if ofA rhs' != mainRhs then
            typeRenames := typeRenames.insert k (makeLinkedAlias '%' modIdx k)
            changed := true
      if !changed then break
    -- Fail closed if any colliding `%type` name collides with a local SSA register or block label.
    if !typeRenames.isEmpty then
      let localIds := collectLocalIds rawLs
      for (k, _) in typeRenames.toList do
        if localIds.contains k then
          throw s!"type name {k} collides with local identifier in linked AIR"
    -- Pass 1c: detect colliding `@global` and `internal`/`private` `define` functions (with fixpoint).
    let mut globalRenames : Std.HashMap String String := {}
    for _ in [0 : linkedGlobals.size + linkedFns.size + 1] do
      let mut changed := false
      for (k, rhs) in linkedGlobals do
        if globalRenames.contains k then continue
        let (rhsRew, _, _) := rewriteLinkedLine (chars rhs) 0 0 typeRenames globalRenames
        if let some mainRhs := globals.get? k then
          if stripTrailingMeta (ofA rhsRew) != stripTrailingMeta mainRhs then
            if isPrivateOrInternalRhs rhs then
              globalRenames := globalRenames.insert k (makeLinkedAlias '@' modIdx k)
              changed := true
            else
              throw s!"conflicting definition for external global {k} while merging linked AIR"
      for (nm, isPriv, bodyLs) in linkedFns do
        let key := "@" ++ nm
        if globalRenames.contains key then continue
        if isPriv && declared.contains nm && !defined.contains nm then
          globalRenames := globalRenames.insert key (makeLinkedAlias '@' modIdx key)
          changed := true
        else if defined.contains nm then
          let rewBody := bodyLs.map fun bl => (rewriteLinkedLine bl 0 0 typeRenames globalRenames).1
          if isPriv then
            if defBodies.get? nm != some (normalizeFnBody rewBody) then
              globalRenames := globalRenames.insert key (makeLinkedAlias '@' modIdx key)
              changed := true
          else
            if defIsPriv.getD nm false then
              throw s!"external linked function @{nm} collides with private/internal definition in main AIR"
            if defBodies.get? nm != some (normalizeFnBody rewBody) then
              throw s!"conflicting definition for external function @{nm} while merging linked AIR"
      if !changed then break
    -- Pass 2: rewrite `!N`, `#N`, and renamed `%type`/`@global` references across the linked module.
    let mut ls : Array A := Array.mkEmpty rawLs.size
    let mut nextMaxMd := maxMd
    let mut nextMaxAttr := maxAttr
    for l in rawLs do
      let (l', mMd, mAttr) := rewriteLinkedLine l mdOffset attrOffset typeRenames globalRenames
      nextMaxMd := max nextMaxMd mMd
      nextMaxAttr := max nextMaxAttr mAttr
      ls := ls.push l'
    maxMd := nextMaxMd
    maxAttr := nextMaxAttr
    -- Pass 3: merge rewritten top-level items into the accumulator.
    let mut i := 0
    while i < ls.size do
      let l := ls[i]!
      if let some nm := fnHeadName? l "define " then
        let mut j := i + 1
        while j < ls.size && !isClosingBraceLine ls[j]! do j := j + 1
        let stop := if j < ls.size then j else ls.size - 1
        if !defined.contains nm then
          defined := defined.insert nm true
          defIsPriv := defIsPriv.insert nm (isPrivateOrInternalDefine l)
          defBodies := defBodies.insert nm (normalizeFnBody (ls.extract i (stop + 1)))
          addedDefines := addedDefines.insert nm true
          extraDefs := extraDefs.push ""
          for k in [i:stop + 1] do extraDefs := extraDefs.push (ofA ls[k]!)
        i := stop + 1
      else if let some nm := fnHeadName? l "declare " then
        if !defined.contains nm && !declared.contains nm then
          declared := declared.insert nm true
          extraDecls := extraDecls.push (nm, ofA l)
        i := i + 1
      else if let some (k, rhs) := lhsSplit? l '%' then
        if !types.contains k then
          types := types.insert k rhs
          extraTypes := extraTypes.push (ofA l)
        i := i + 1
      else if let some (k, rhs) := lhsSplit? l '@' then
        if !globals.contains k then
          globals := globals.insert k rhs
          extraGlobals := extraGlobals.push (ofA l)
        i := i + 1
      else if let some k := attrKey? l then
        if !attrs.contains k then
          attrs := attrs.insert k true
          extraAttrs := extraAttrs.push (ofA l)
        i := i + 1
      else if let some k := lhsKey? l '!' then
        if isNumericMetaKey k || !metas.contains k then
          metas := metas.insert k true
          extraMetas := extraMetas.push (ofA l)
        i := i + 1
      else
        i := i + 1
  if extraTypes.isEmpty && extraGlobals.isEmpty && extraDefs.isEmpty &&
      extraDecls.isEmpty && extraAttrs.isEmpty && extraMetas.isEmpty then
    return mainLl
  -- Strip `declare` lines from `mainLines` and `extraDecls` whose functions are now defined in `extraDefs`.
  let keptMain := mainLines.filterMap fun l =>
    match fnHeadName? l "declare " with
    | some nm => if addedDefines.contains nm then none else some (ofA l)
    | none => some (ofA l)
  let keptDecls := extraDecls.filterMap fun (nm, line) =>
    if addedDefines.contains nm then none else some line
  -- Place new type definitions at top (before functions) so Parse.scan sees them cleanly,
  -- and append globals, defs, decls, attrs, and shifted/non-colliding metadata at the end.
  let out := extraTypes ++ keptMain ++ extraGlobals ++ extraDefs ++ keptDecls ++ extraAttrs ++ extraMetas
  return "\n".intercalate out.toList

/-- Merge linked AIR modules into `mainLl`, appending alpha-renamed/non-colliding `define` bodies,
`declare`s, type definitions, globals, attribute groups, and metadata; fails closed on conflicting
external global definitions. -/
def mergeLinkedAir (mainLl : String) (linkedLls : List String) : String :=
  match mergeLinkedAirChecked mainLl linkedLls with
  | .ok s => s
  | .error msg => s!"; {msg}\n__airlean_merge_conflict_error__"

theorem cases_iff (entries : List (Option String)) (k : Nat) (e : String) :
    (k, e) ∈ cases entries ↔ entries[k]? = some (some e) := by
  simp [cases, List.mem_zipIdx_iff_getElem?]

end AIRLean.IR.Devirt
