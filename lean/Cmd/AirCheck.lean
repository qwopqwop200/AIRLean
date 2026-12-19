import AIRLean.Rec.Cert
import AIRLean.Check.Replay
import AIRLean.Sem.MathTab
import AIRLean.Verdict.Seal

namespace AIRLean.Cmd.AirCheck

/-!
`lake exe airlean-bin airlean-check CERT [--recording REC] [--math FILE]`: re-check a witness certificate
(`airlean verify` calls it, `AIRLean.Rec.Cert`); a fault finding of the interpreter is replayed by
`AIRLean.Check.Replay` on `AIRLean.Check.Machine.concrete`. `--math FILE`: the running GPU's
measured math tables (`AIRLean.Sem.MathTab`); with them the machine computes the tabled functions
and `simdgroup_matrix` products (the machine's `measured`).
Prints `VERDICT: REASON`; exit 0 verified, 1 refuted, 3 cannot check, 2 usage.
-/

open Lean AIRLean.Rec.Cert AIRLean.Check

def parseArgs (args : List String) :
    Except String (String × Option String × Option String × Replay.Limits) := do
  let rec go (rest : List String) (cert? : Option String) (rec? : Option String)
      (math? : Option String) (lim : Replay.Limits) :
      Except String (String × Option String × Option String × Replay.Limits) := do
    match rest with
    | [] =>
      match cert? with
      | some c => pure (c, rec?, math?, lim)
      | none => throw "missing certificate path"
    | "--recording" :: r :: xs => go xs cert? (some r) math? lim
    | "--math" :: m :: xs => go xs cert? rec? (some m) lim
    | "--max-bytes" :: v :: xs =>
      let some n := v.toNat? | throw s!"invalid --max-bytes: {v}"
      go xs cert? rec? math? { lim with maxBytes := n }
    | "--max-steps" :: v :: xs =>
      let some n := v.toNat? | throw s!"invalid --max-steps: {v}"
      go xs cert? rec? math? { lim with stepCap := n }
    | "--max-moves" :: v :: xs =>
      let some n := v.toNat? | throw s!"invalid --max-moves: {v}"
      go xs cert? rec? math? { lim with moveCap := n }
    | "--max-trace" :: v :: xs =>
      let some n := v.toNat? | throw s!"invalid --max-trace: {v}"
      go xs cert? rec? math? { lim with traceCap := n }
    | "--max-releases" :: v :: xs =>
      let some n := v.toNat? | throw s!"invalid --max-releases: {v}"
      go xs cert? rec? math? { lim with releaseCap := n }
    | flag :: xs =>
      if flag.startsWith "-" then throw s!"unknown option: {flag}"
      else if cert?.isSome then throw s!"unexpected argument: {flag}"
      else go xs (some flag) rec? math? lim
  go args none none none {}

def main (args : List String) : IO UInt32 := do
  let (certPath, recArg, math, lim) ← match parseArgs args with
    | .ok parsed => pure parsed
    | .error e =>
      IO.eprintln s!"usage: airlean-check CERT.json [--recording REC.jsonl] [--math FILE] [--max-bytes N] [--max-steps N] [--max-moves N] [--max-trace N] [--max-releases N] ({e})"
      return 2
  let tab? ← match math with
    | none => pure none
    | some f => match AIRLean.Sem.MathTab.Tab.ofBytes (← IO.FS.readBinFile f) with
      | .ok t => pure (some t)
      | .error e => IO.eprintln s!"{f}: {e}"; return 2
  let mach (mod : AIRLean.IR.Module) : Machine _ _ := match tab? with
    | none => Machine.concrete mod
    | some t =>
      let m := Machine.concrete mod
      let ftz := mod.compileOptions.contains "air.compile.denorms_disable"
      { m with ops := AIRLean.Sem.MathTab.ops t ftz m.ops, measured := true }
  let replay cert r d raw air := Replay.hook mach cert r d raw air lim
  let (v, why, cert?) ← try
      match Json.parse (← IO.FS.readFile certPath) with
      | .ok cert =>
        let (v, why) ← run cert recArg replay
        pure (v, why, some cert)
      | .error e => pure (Verdict.cannotCheck, s!"the certificate is not JSON: {e}", none)
    catch e => pure (Verdict.cannotCheck, s!"cannot read the certificate: {e}", none)
  if v == Verdict.verified then
    if let some cert := cert? then
      let f := cert.getObjValD "finding"
      let d := cert.getObjValD "dispatch"
      let dec := (cert.getObjValAs? String "decider").toOption.getD ""
      if !dec.isEmpty then
        let source := (f.getObjValAs? String "source").toOption.getD ""
        let kind := (f.getObjValAs? String "kind").toOption.getD ""
        let tier := (f.getObjValAs? String "tier").toOption.getD ""
        let kernel := (f.getObjValAs? String "kernel").toOption.getD
          ((d.getObjValAs? String "kernel").toOption.getD "")
        let line := AIRLean.Verdict.Seal.optNat (f.getObjValD "line")
        if !source.isEmpty && (tier == AIRLean.Verdict.Seal.DEFINITE || tier == AIRLean.Verdict.Seal.CONFIRMED) then
          AIRLean.Verdict.Seal.appendRecord
            { decider := dec, source, kind, tier, kernel, line }
      else
        let rawSource := (f.getObjValAs? String "source").toOption.getD "sem"
        let source := if ["sem", "tensor-op", "hazard-sem", "api-residency"].contains rawSource then rawSource else "sem"
        let kind := (f.getObjValAs? String "kind").toOption.getD ""
        -- airlean-check replays witness certificates without GPU execution: never copy an
        -- untrusted `tier` (e.g. "confirmed") from input JSON.
        let tier := AIRLean.Verdict.Seal.DEFINITE
        let kernel := (d.getObjValAs? String "renamed_to").toOption.getD
          ((d.getObjValAs? String "kernel").toOption.getD "")
        let line := AIRLean.Verdict.Seal.optNat (f.getObjValD "line")
        AIRLean.Verdict.Seal.appendRecord
          { decider := "airlean-check", source, kind, tier, kernel, line }
  IO.println s!"{v.text}: {why}"
  return v.exit

end AIRLean.Cmd.AirCheck
