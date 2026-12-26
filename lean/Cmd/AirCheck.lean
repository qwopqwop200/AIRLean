import AIRLean.Rec.Cert
import AIRLean.Check.ReplayDefs
import AIRLean.Sem.MathTab
import AIRLean.Sem.FastDiv
import AIRLean.Verdict.Seal
import AIRLean.JsonUtil
import Cmd.JsonRpc

namespace AIRLean.Cmd.AirCheck

/-! `lake exe airlean-bin airlean-check CERT [--recording REC] [--math FILE] [--rcp FILE]`
or `--serve [--math FILE] [--rcp FILE] [--max-* N]`: re-checks witness certificates via
`AIRLean.Rec.Cert` / `AIRLean.Rec.DeciderCert` / `AIRLean.Check.Replay`.
Exit 0 verified, 1 refuted, 3 cannot check, 2 usage. -/

open Lean AIRLean.Rec.Cert AIRLean.Check AIRLean.JsonUtil AIRLean.Cmd.JsonRpc

structure CliOpts where
  cert? : Option String := none
  serve : Bool := false
  rec? : Option String := none
  math? : Option String := none
  rcp? : Option String := none
  lim : Replay.Limits := {}

private def strFlags : List (String × (CliOpts → String → CliOpts)) := [
  ("--recording", fun o v => { o with rec? := some v }),
  ("--math", fun o v => { o with math? := some v }),
  ("--rcp", fun o v => { o with rcp? := some v })]

private def limFlags : List (String × (Replay.Limits → Nat → Replay.Limits)) := [
  ("--max-bytes", fun l n => { l with maxBytes := n }),
  ("--max-steps", fun l n => { l with stepCap := n }),
  ("--max-moves", fun l n => { l with moveCap := n }),
  ("--max-trace", fun l n => { l with traceCap := n }),
  ("--max-releases", fun l n => { l with releaseCap := n })]

def parseArgs (args : List String) : Except String CliOpts :=
  let rec go (rest : List String) (o : CliOpts) : Except String CliOpts := do
    match rest with
    | [] =>
      if o.serve then
        if o.cert?.isSome then throw "unexpected certificate path with --serve"
        pure o
      else if o.cert?.isSome then pure o
      else throw "missing certificate path"
    | "--serve" :: xs => go xs { o with serve := true }
    | flag :: v :: xs =>
      if let some set := strFlags.lookup flag then
        if v.isEmpty || v.startsWith "-" then throw s!"missing value for {flag}"
        else go xs (set o v)
      else if let some set := limFlags.lookup flag then
        let some n := v.toNat? | throw s!"invalid {flag}: {v}"
        go xs { o with lim := set o.lim n }
      else if flag.startsWith "-" then throw s!"unknown option: {flag}"
      else if o.cert?.isSome then throw s!"unexpected argument: {flag}"
      else go (v :: xs) { o with cert? := some flag }
    | [flag] =>
      if flag.startsWith "-" then throw s!"unknown option: {flag}"
      else if o.cert?.isSome then throw s!"unexpected argument: {flag}"
      else go [] { o with cert? := some flag }
  go args {}

private def loadRcpFile (f : String) : IO (Except String ByteArray) := do
  try
    let bytes ← IO.FS.readBinFile f
    return if bytes.size != 1 <<< 23 then .error s!"{f}: not a reciprocal table" else .ok bytes
  catch e => return .error s!"{f}: {e}"

def checkCertJson (tab? : Option AIRLean.Sem.MathTab.Tab) (rcp? : Option ByteArray) (cert : Json)
    (recArg : Option String) (lim : Replay.Limits) :
    IO (Verdict × String × Option AIRLean.Verdict.Seal.Record) := do
  let certNax := jBool cert "nax"
  let mach (mod : AIRLean.IR.Module) : Machine _ _ :=
    let m := Machine.concrete mod (jBool? cert "ftz") certNax
      (certNax && jBool cert "nax_coop_verified") (certNax && jBool cert "nax_conv2d_verified")
    let m := match tab? with
      | none => m
      | some t => { m with ops := AIRLean.Sem.MathTab.ops t m.ftz m.ops, measured := true,
                           measuredExp2 := t.hasExp2, measuredTableFtz := t.tableFtz }
    match rcp? with
    | none => m
    | some t => { m with ops := AIRLean.Sem.FastDiv.ops t m.ops, measuredRcp := true }
  let replay cert r d raw air := Replay.hook mach cert r d raw air lim
  let version := (jGet? cert "schema_version").bind AIRLean.Rec.Cert.intOf
  let schemaOk := jStr? cert "schema" == some AIRLean.Rec.Cert.SCHEMA && (version == some 1 || version == some 2)
  if schemaOk && !(jStr cert "decider").isEmpty then
    let ((st, why), s?) ← AIRLean.Rec.DeciderCert.checkWithSeal cert recArg
    let v : Verdict := match st with | .verified => .verified | .refuted => .refuted | .cannotCheck => .cannotCheck
    return (v, why, if v == .verified then s? else none)
  else
    let (v, why) ← run cert recArg replay
    let s? : Option AIRLean.Verdict.Seal.Record :=
      if v == Verdict.verified then
        let f := cert.getObjValD "finding"
        let d := cert.getObjValD "dispatch"
        let rawSource := jStr f "source" "sem"
        let kind := jStr f "kind"
        if kind == "launch-limit" && rawSource == "launch" then none
        else
          let source := if ["sem", "tensor-op", "hazard-sem", "api-residency"].contains rawSource
            then rawSource else "sem"
          let kernel := (jStr? d "renamed_to").getD (jStr d "kernel")
          let line := AIRLean.Verdict.Seal.optNat (f.getObjValD "line")
          let rule := jStr (jGet f "fact") "rule"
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
  match jGet? j k with
  | none | some .null => .ok d
  | some (.num n) => if n.exponent == 0 && n.mantissa ≥ 0 then .ok n.mantissa.toNat
                     else .error s!"invalid {k}: expected non-negative integer"
  | some _ => .error s!"invalid {k}: expected non-negative integer"

private def reqOptStr (j : Json) (k : String) (d : Option String) : Except String (Option String) :=
  match jGet? j k with
  | none | some .null => .ok d
  | some (.str s) => .ok (if s.isEmpty then d else some s)
  | some _ => .error s!"invalid {k}: expected string or null"

private def reqLimits (base : Replay.Limits) (j : Json) : Except String Replay.Limits := do
  pure { maxBytes := ← reqOptNat j "max_bytes" base.maxBytes,
         stepCap := ← reqOptNat j "max_steps" base.stepCap,
         moveCap := ← reqOptNat j "max_moves" base.moveCap,
         traceCap := ← reqOptNat j "max_trace" base.traceCap,
         releaseCap := ← reqOptNat j "max_releases" base.releaseCap }

private def appendIfVerified (v : Verdict) (seal? : Option AIRLean.Verdict.Seal.Record) : IO Unit := do
  if v == Verdict.verified then if let some rec := seal? then AIRLean.Verdict.Seal.appendRecord rec

def handleServeLine (tab? : Option AIRLean.Sem.MathTab.Tab) (defaultRcp? : Option ByteArray)
    (defaultRec? : Option String) (defaultLim : Replay.Limits) (line : String) : IO Json := do
  let runReq : ExceptT String IO (Verdict × String × Option AIRLean.Verdict.Seal.Record) := do
    let parsed ← ExceptT.mk <| pure (Json.parse line |>.mapError (s!"invalid request JSON: {·}"))
    let req@(.obj _) := parsed | throw "invalid request JSON: expected JSON object"
    let recArg ← ExceptT.mk <| pure (reqOptStr req "recording" defaultRec?)
    let rcpOverride? ← ExceptT.mk <| pure (reqOptStr req "rcp" none)
    let lim ← ExceptT.mk <| pure (reqLimits defaultLim req)
    let rcp? ← match rcpOverride? with
      | none => pure defaultRcp?
      | some f => some <$> ExceptT.mk (loadRcpFile f)
    match jGet? req "cert_json" with
    | some c@(.obj _) => liftM (checkCertJson tab? rcp? c recArg lim)
    | none | some .null =>
      match jGet? req "cert" with
      | some (.str p) => if p.isEmpty then throw "invalid cert: empty path" else liftM (checkCertPath tab? rcp? p recArg lim)
      | none | some .null => throw "missing cert or cert_json in request"
      | some _ => throw "invalid cert: expected string"
    | some _ => throw "invalid cert_json: expected JSON object"
  let (v, why, seal?) ← try
      match ← runReq.run with | .ok r => pure r | .error e => pure (Verdict.cannotCheck, e, none)
    catch e => pure (Verdict.cannotCheck, s!"request failed: {e}", none)
  appendIfVerified v seal?
  return Json.mkObj [("verdict", .str v.text), ("exit", (v.exit.toNat : Json)), ("reason", .str why)]

def serveLoop (tab? : Option AIRLean.Sem.MathTab.Tab) (defaultRcp? : Option ByteArray)
    (defaultRec? : Option String) (defaultLim : Replay.Limits) : IO UInt32 :=
  runLinesIO fun line => (some ·.compress) <$> handleServeLine tab? defaultRcp? defaultRec? defaultLim line

private def loadOpt {α} (p? : Option String) (load : String → IO (Except String α)) : IO (Option (Option α)) :=
  match p? with
  | none => pure (some none)
  | some f => do match ← load f with | .ok v => pure (some (some v)) | .error e => IO.eprintln e; pure none

def main (args : List String) : IO UInt32 := do
  let opts ← match parseArgs args with
    | .ok parsed => pure parsed
    | .error e =>
      IO.eprintln s!"usage: airlean-check CERT.json [--recording REC.jsonl] [--math FILE] [--rcp FILE] [--max-bytes N] [--max-steps N] [--max-moves N] [--max-trace N] [--max-releases N] | airlean-check --serve [--math FILE] [--rcp FILE] [--max-* N] ({e})"
      return 2
  let some tab? ← loadOpt opts.math? (fun f => do
    try pure ((AIRLean.Sem.MathTab.Tab.ofBytes (← IO.FS.readBinFile f)).mapError (s!"{f}: {·}"))
    catch e => pure (.error s!"{f}: {e}")) | return 2
  let some rcp? ← loadOpt opts.rcp? loadRcpFile | return 2
  if opts.serve then return ← serveLoop tab? rcp? opts.rec? opts.lim
  let (v, why, seal?) ← checkCertPath tab? rcp? (opts.cert?.getD "") opts.rec? opts.lim
  appendIfVerified v seal?
  IO.println s!"{v.text}: {why}"
  return v.exit

end AIRLean.Cmd.AirCheck
