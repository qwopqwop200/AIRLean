import AIRLean.Rec.Cert
import AIRLean.Check.Replay
import AIRLean.Sem.MathTab
import AIRLean.Verdict.Seal

/-!
`lake exe airlean-check CERT [--recording REC] [--math FILE]`: re-check a witness certificate
(`airlean verify` calls it, `AIRLean.Rec.Cert`); a fault finding of the interpreter is replayed by
`AIRLean.Check.Replay` on `AIRLean.Check.Machine.concrete`. `--math FILE`: the running GPU's
measured math tables (`AIRLean.Sem.MathTab`); with them the machine computes the tabled functions
and `simdgroup_matrix` products (the machine's `measured`).
Prints `VERDICT: REASON`; exit 0 verified, 1 refuted, 3 cannot check, 2 usage.
-/

open Lean AIRLean.Rec.Cert AIRLean.Check

def main (args : List String) : IO UInt32 := do
  let (args, math) := match args.reverse with
    | f :: "--math" :: rest => (rest.reverse, some f)
    | _ => (args, none)
  let (certPath, recArg) ← match args with
    | [c] => pure (c, none)
    | [c, "--recording", r] => pure (c, some r)
    | _ =>
      IO.eprintln "usage: airlean-check CERT.json [--recording REC.jsonl] [--math FILE]"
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
  let replay := Replay.hook mach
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
      let source := (f.getObjValAs? String "source").toOption.getD "sem"
      let kind := (f.getObjValAs? String "kind").toOption.getD ""
      let tier := (f.getObjValAs? String "tier").toOption.getD "definite"
      let kernel := (d.getObjValAs? String "renamed_to").toOption.getD
        ((d.getObjValAs? String "kernel").toOption.getD "")
      let line := AIRLean.Verdict.Seal.optNat (f.getObjValD "line")
      AIRLean.Verdict.Seal.appendRecord
        { decider := "airlean-check", source, kind, tier, kernel, line }
  IO.println s!"{v.text}: {why}"
  return v.exit
