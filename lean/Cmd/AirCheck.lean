import AIRLean.Rec.Cert
import AIRLean.Check.Replay
import AIRLean.Sem.MathTab
import AIRLean.Sem.FastDiv
import AIRLean.Verdict.Seal

namespace AIRLean.Cmd.AirCheck

/-!
`lake exe airlean-bin airlean-check CERT [--recording REC] [--math FILE] [--rcp FILE]`: re-check a
witness certificate (`airlean verify` calls it, `AIRLean.Rec.Cert`); a fault finding of the
interpreter is replayed by `AIRLean.Check.Replay` on `AIRLean.Check.Machine.concrete`.
`--math FILE`: the running GPU's measured math tables (`AIRLean.Sem.MathTab`); with them the machine
computes the tabled functions and `simdgroup_matrix` products (the machine's `measured`).
`--rcp FILE`: the running GPU's measured fast fp32 reciprocal table (2^23 signed bytes,
`AIRLean.Sem.FastDiv`); with it (under `ftz = true`) the machine computes computed-divisor
index-path fast fp32 divisions (`measuredRcp`).
Prints `VERDICT: REASON`; exit 0 verified, 1 refuted, 3 cannot check, 2 usage.

Persistent server mode (`V29a`):
`lake exe airlean-bin airlean-check --serve [--math FILE] [--rcp FILE] [--max-* N]`
Reads one JSON request object per line on stdin:
  `{"cert": "CERT.json", "recording": "REC.jsonl" (optional), "rcp": "RCP.raw" (optional), "max_bytes": N, ...}`
  or `{"cert_json": {...}, "recording": ...}`
and writes one compact JSON response line per request on stdout (flushed immediately):
  `{"verdict": "verified"|"refuted"|"cannot check", "exit": 0|1|3, "reason": "..."}`
Exits 0 cleanly on stdin EOF.
-/

open Lean AIRLean.Rec.Cert AIRLean.Check

structure CliOpts where
  cert? : Option String := none
  serve : Bool := false
  rec? : Option String := none
  math? : Option String := none
  rcp? : Option String := none
  lim : Replay.Limits := {}

def parseArgs (args : List String) : Except String CliOpts := do
  let rec go (rest : List String) (o : CliOpts) : Except String CliOpts := do
    match rest with
    | [] =>
      if o.serve then
        if o.cert?.isSome then throw "unexpected certificate path with --serve"
        pure o
      else if o.cert?.isSome then pure o
      else throw "missing certificate path"
    | "--serve" :: xs => go xs { o with serve := true }
    | "--recording" :: r :: xs =>
      if r.isEmpty || r.startsWith "-" then throw "missing value for --recording"
      else go xs { o with rec? := some r }
    | "--math" :: m :: xs =>
      if m.isEmpty || m.startsWith "-" then throw "missing value for --math"
      else go xs { o with math? := some m }
    | "--rcp" :: r :: xs =>
      if r.isEmpty || r.startsWith "-" then throw "missing value for --rcp"
      else go xs { o with rcp? := some r }
    | "--max-bytes" :: v :: xs =>
      let some n := v.toNat? | throw s!"invalid --max-bytes: {v}"
      go xs { o with lim := { o.lim with maxBytes := n } }
    | "--max-steps" :: v :: xs =>
      let some n := v.toNat? | throw s!"invalid --max-steps: {v}"
      go xs { o with lim := { o.lim with stepCap := n } }
    | "--max-moves" :: v :: xs =>
      let some n := v.toNat? | throw s!"invalid --max-moves: {v}"
      go xs { o with lim := { o.lim with moveCap := n } }
    | "--max-trace" :: v :: xs =>
      let some n := v.toNat? | throw s!"invalid --max-trace: {v}"
      go xs { o with lim := { o.lim with traceCap := n } }
    | "--max-releases" :: v :: xs =>
      let some n := v.toNat? | throw s!"invalid --max-releases: {v}"
      go xs { o with lim := { o.lim with releaseCap := n } }
    | flag :: xs =>
      if flag.startsWith "-" then throw s!"unknown option: {flag}"
      else if o.cert?.isSome then throw s!"unexpected argument: {flag}"
      else go xs { o with cert? := some flag }
  go args {}

private def loadRcpFile (f : String) : IO (Except String ByteArray) := do
  try
    let bytes ← IO.FS.readBinFile f
    if bytes.size != 1 <<< 23 then
      return .error s!"{f}: not a reciprocal table"
    return .ok bytes
  catch e =>
    return .error s!"{f}: {e}"

def checkCertJson (tab? : Option AIRLean.Sem.MathTab.Tab) (rcp? : Option ByteArray) (cert : Json)
    (recArg : Option String) (lim : Replay.Limits) :
    IO (Verdict × String × Option AIRLean.Verdict.Seal.Record) := do
  let certFtz? : Option Bool := (cert.getObjValAs? Bool "ftz").toOption
  let certNax : Bool := (cert.getObjValAs? Bool "nax").toOption.getD false
  let certNaxCoop : Bool := certNax && (cert.getObjValAs? Bool "nax_coop_verified").toOption.getD false
  let certNaxConv : Bool := certNax && (cert.getObjValAs? Bool "nax_conv2d_verified").toOption.getD false
  let mach (mod : AIRLean.IR.Module) : Machine _ _ :=
    let m := Machine.concrete mod certFtz? certNax certNaxCoop certNaxConv
    let m := match tab? with
      | none => m
      | some t =>
        { m with ops := AIRLean.Sem.MathTab.ops t m.ftz m.ops, measured := true,
                 measuredExp2 := t.hasExp2, measuredTableFtz := t.tableFtz }
    match rcp? with
    | none => m
    | some t =>
      { m with ops := AIRLean.Sem.FastDiv.ops t m.ops, measuredRcp := true }
  let replay cert r d raw air := Replay.hook mach cert r d raw air lim
  let version := (cert.getObjVal? "schema_version").toOption.bind AIRLean.Rec.Cert.intOf
  let schemaOk := (cert.getObjVal? "schema").toOption == some (.str AIRLean.Rec.Cert.SCHEMA) &&
    (version == some 1 || version == some 2)
  let dec := (cert.getObjValAs? String "decider").toOption.getD ""
  if schemaOk && !dec.isEmpty then
    let ((st, why), s?) ← AIRLean.Rec.DeciderCert.checkWithSeal cert recArg
    let v : Verdict := match st with
      | .verified => .verified | .refuted => .refuted | .cannotCheck => .cannotCheck
    return (v, why, if v == .verified then s? else none)
  else
    let (v, why) ← run cert recArg replay
    let s? : Option AIRLean.Verdict.Seal.Record :=
      if v == Verdict.verified then
        let f := cert.getObjValD "finding"
        let d := cert.getObjValD "dispatch"
        let rawSource := (f.getObjValAs? String "source").toOption.getD "sem"
        let kind := (f.getObjValAs? String "kind").toOption.getD ""
        if kind == "launch-limit" && rawSource == "launch" then none
        else
          let source := if ["sem", "tensor-op", "hazard-sem", "api-residency"].contains rawSource
            then rawSource else "sem"
          let kernel := (d.getObjValAs? String "renamed_to").toOption.getD
            ((d.getObjValAs? String "kernel").toOption.getD "")
          let line := AIRLean.Verdict.Seal.optNat (f.getObjValD "line")
          let rule := ((f.getObjValD "fact").getObjValAs? String "rule").toOption.getD ""
          -- airlean-check replays witness certificates without GPU execution: never copy an
          -- untrusted `tier` (e.g. "confirmed") from input JSON.
          some { decider := "airlean-check", source, kind,
                 tier := AIRLean.Verdict.Seal.DEFINITE, kernel, line, rule }
      else none
    return (v, why, s?)

def checkCertPath (tab? : Option AIRLean.Sem.MathTab.Tab) (rcp? : Option ByteArray)
    (certPath : String) (recArg : Option String) (lim : Replay.Limits) :
    IO (Verdict × String × Option AIRLean.Verdict.Seal.Record) := do
  try
    match Json.parse (← IO.FS.readFile certPath) with
    | .ok cert => checkCertJson tab? rcp? cert recArg lim
    | .error e => pure (Verdict.cannotCheck, s!"the certificate is not JSON: {e}", none)
  catch e => pure (Verdict.cannotCheck, s!"cannot read the certificate: {e}", none)

private def reqOptNat (j : Json) (k : String) (d : Nat) : Except String Nat :=
  match j.getObjVal? k with
  | .error _ | .ok .null => .ok d
  | .ok (.num n) =>
    if n.exponent == 0 && n.mantissa ≥ 0 then .ok n.mantissa.toNat
    else .error s!"invalid {k}: expected non-negative integer"
  | .ok _ => .error s!"invalid {k}: expected non-negative integer"

private def reqLimits (base : Replay.Limits) (j : Json) : Except String Replay.Limits := do
  pure {
    maxBytes := ← reqOptNat j "max_bytes" base.maxBytes,
    stepCap := ← reqOptNat j "max_steps" base.stepCap,
    moveCap := ← reqOptNat j "max_moves" base.moveCap,
    traceCap := ← reqOptNat j "max_trace" base.traceCap,
    releaseCap := ← reqOptNat j "max_releases" base.releaseCap }

def handleServeLine (tab? : Option AIRLean.Sem.MathTab.Tab) (defaultRcp? : Option ByteArray)
    (defaultRec? : Option String) (defaultLim : Replay.Limits) (line : String) : IO Json := do
  let (v, why, seal?) ← try
      match Json.parse line with
      | .error e => pure (Verdict.cannotCheck, s!"invalid request JSON: {e}", none)
      | .ok req@(.obj _) =>
        let recArg? : Except String (Option String) := match req.getObjVal? "recording" with
          | .error _ | .ok .null => .ok defaultRec?
          | .ok (.str s) => .ok (if s.isEmpty then defaultRec? else some s)
          | .ok _ => .error "invalid recording: expected string or null"
        let rcpPath? : Except String (Option String) := match req.getObjVal? "rcp" with
          | .error _ | .ok .null => .ok none
          | .ok (.str s) => .ok (if s.isEmpty then none else some s)
          | .ok _ => .error "invalid rcp: expected string or null"
        match recArg?, rcpPath?, reqLimits defaultLim req with
        | .error e, _, _ => pure (Verdict.cannotCheck, e, none)
        | _, .error e, _ => pure (Verdict.cannotCheck, e, none)
        | _, _, .error e => pure (Verdict.cannotCheck, e, none)
        | .ok recArg, .ok rcpOverride?, .ok lim =>
          let reqRcp? : Except String (Option ByteArray) ← match rcpOverride? with
            | none => pure (.ok defaultRcp?)
            | some f => do
              match ← loadRcpFile f with
              | .ok bytes => pure (.ok (some bytes))
              | .error e => pure (.error e)
          match reqRcp? with
          | .error e => pure (Verdict.cannotCheck, e, none)
          | .ok rcp? =>
            match req.getObjVal? "cert_json" with
            | .ok c@(.obj _) => checkCertJson tab? rcp? c recArg lim
            | .error _ | .ok .null =>
              match req.getObjVal? "cert" with
              | .ok (.str certPath) =>
                if certPath.isEmpty then pure (Verdict.cannotCheck, "invalid cert: empty path", none)
                else checkCertPath tab? rcp? certPath recArg lim
              | .error _ | .ok .null => pure (Verdict.cannotCheck, "missing cert or cert_json in request", none)
              | .ok _ => pure (Verdict.cannotCheck, "invalid cert: expected string", none)
            | .ok _ => pure (Verdict.cannotCheck, "invalid cert_json: expected JSON object", none)
      | .ok _ => pure (Verdict.cannotCheck, "invalid request JSON: expected JSON object", none)
    catch e => pure (Verdict.cannotCheck, s!"request failed: {e}", none)
  if v == Verdict.verified then
    if let some rec := seal? then
      AIRLean.Verdict.Seal.appendRecord rec
  return Json.mkObj [
    ("verdict", .str v.text),
    ("exit", (v.exit.toNat : Json)),
    ("reason", .str why)]

def serveLoop (tab? : Option AIRLean.Sem.MathTab.Tab) (defaultRcp? : Option ByteArray)
    (defaultRec? : Option String) (defaultLim : Replay.Limits) : IO UInt32 := do
  let inp ← IO.getStdin
  let out ← IO.getStdout
  repeat
    let line ← inp.getLine
    if line.isEmpty then break
    let trimmed := line.trimAscii.toString
    if trimmed.isEmpty then continue
    let resp ← handleServeLine tab? defaultRcp? defaultRec? defaultLim trimmed
    out.putStrLn resp.compress
    out.flush
  return 0

def main (args : List String) : IO UInt32 := do
  let opts ← match parseArgs args with
    | .ok parsed => pure parsed
    | .error e =>
      IO.eprintln s!"usage: airlean-check CERT.json [--recording REC.jsonl] [--math FILE] [--rcp FILE] [--max-bytes N] [--max-steps N] [--max-moves N] [--max-trace N] [--max-releases N] | airlean-check --serve [--math FILE] [--rcp FILE] [--max-* N] ({e})"
      return 2
  let tab? ← match opts.math? with
    | none => pure none
    | some f =>
      let bytes ← try IO.FS.readBinFile f
        catch e => IO.eprintln s!"{f}: {e}"; return 2
      match AIRLean.Sem.MathTab.Tab.ofBytes bytes with
      | .ok t => pure (some t)
      | .error e => IO.eprintln s!"{f}: {e}"; return 2
  let rcp? ← match opts.rcp? with
    | none => pure none
    | some f =>
      match ← loadRcpFile f with
      | .ok bytes => pure (some bytes)
      | .error e => IO.eprintln e; return 2
  if opts.serve then
    return ← serveLoop tab? rcp? opts.rec? opts.lim
  let certPath := opts.cert?.getD ""
  let (v, why, seal?) ← checkCertPath tab? rcp? certPath opts.rec? opts.lim
  if v == Verdict.verified then
    if let some rec := seal? then
      AIRLean.Verdict.Seal.appendRecord rec
  IO.println s!"{v.text}: {why}"
  return v.exit

end AIRLean.Cmd.AirCheck
