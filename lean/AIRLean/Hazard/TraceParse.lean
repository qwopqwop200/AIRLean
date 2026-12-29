import Lean.Data.Json
import AIRLean.Hazard.CmdOrderDefs
import AIRLean.Hazard.HazardRules
import AIRLean.Hazard.HeapAlias
import AIRLean.Rec.Recording

/-!
# Shared pure JSON parsers and formatters for inter-dispatch hazard traces

Extracted from `Cmd.HazardCheck` so both `AIRLean.Native.Pipeline` and `Cmd.HazardCheck`
can parse `Trace`, `Ctx`, `BufRange`, `Byte`, and format `Rel` / `Verdict` / `Tier`
without importing `Cmd.*` into `AIRLean.*`.
-/

namespace AIRLean.Hazard.TraceParse
open Lean AIRLean.CmdOrder AIRLean.HazardRules
open AIRLean.Rec (natAt boolAt optAt)

private def optOf {α : Type} (v : Json) (f : Json → Except String α) : Except String (Option α) :=
  match v with | .null => pure none | x => some <$> f x

def arr (j : Json) (k : String) : Except String (Array Json) := (j.getObjValD k).getArr?
def natsAt (r : Json) (i : Nat) : Except String (List Nat) := do (← (← r.getArrVal? i).getArr?).toList.mapM Json.getNat?
def rows {β : Type} (j : Json) (k : String) (f : Json → Except String β) : Except String (List β) := do (← arr j k).toList.mapM f

/-- Rows of optional key `k` (`[]` when absent/null). -/
def qrows {β : Type} (j : Json) (k : String) (f : Json → Except String β) : Except String (List β) :=
  match j.getObjValD k with | .null => pure [] | _ => rows j k f

def parseTrace (j : Json) : Except String (Trace × (Op → Nat → Bool)) := do
  let untr : Std.HashSet Nat := Std.HashSet.ofList (← rows j "untracked" Json.getNat?)
  let texs : Std.HashSet Nat := Std.HashSet.ofList (← qrows j "textures" Json.getNat?)
  let mwl : Std.HashSet (Nat × Nat) := Std.HashSet.ofList (← rows j "may_write" fun r => do pure (← natAt r 0, ← natAt r 1))
  let elemOr {α} (p : Json → Except String α) (d : α) (r : Json) (i : Nat) : Except String α :=
    match r.getArrVal? i with | .ok v => p v | .error _ => pure d
  let optAtD (r : Json) (i : Nat) : Except String (Option Nat) :=
    match r.getArrVal? i with | .ok .null | .error _ => pure none | .ok v => some <$> v.getNat?
  let boolD := elemOr Json.getBool? false
  let natD0 := elemOr Json.getNat? 0
  let evc (r : Json) : Except String EvCmd := do pure ⟨← natAt r 0, ← natAt r 1, ← natAt r 2, ← natAt r 3⟩
  let qevc (r : Json) : Except String QEvCmd := do pure ⟨← natAt r 0, ← natAt r 1, ← natAt r 2, ← natAt r 3⟩
  let hev (r : Json) : Except String HostEv := do pure ⟨← natAt r 0, ← natAt r 1, ← natAt r 2⟩
  let fev (r : Json) : Except String FenceEv := do pure ⟨← natAt r 0, ← natAt r 1, ← natAt r 2, ← optAtD r 3⟩
  let opStage (r : Json) : Except String Nat :=
    match r.getArrVal? 8 with
    | .ok (.num _) => natAt r 8
    | _ => match r.getArrVal? 4 with
      | .ok (.num _) => natAt r 4
      | .ok (.bool b) => pure (if b then stageDispatch else stageBlit)
      | _ => pure stageDispatch
  let t : Trace := {
    cbs := ← rows j "cbs" fun r => do pure (← natAt r 0, ⟨← natAt r 1, ← optAt r 2, ← optAt r 3, ← optAt r 4, ← optAt r 5, ← boolD r 6⟩)
    encs := ← rows j "encs" fun r => do pure (← natAt r 0, ⟨← natAt r 1, ← natAt r 2, ← boolAt r 3, ← boolAt r 4, ← boolD r 5⟩)
    ops := ← rows j "ops" fun r => do pure ⟨← natAt r 0, ← natAt r 1, ← natAt r 2, ← natsAt r 3, ← opStage r⟩
    barriers := ← rows j "barriers" fun r => do
      pure ⟨← natAt r 0, ← natAt r 1, ← boolAt r 2, ← natsAt r 3, ← boolD r 4, ← natD0 r 5, ← natD0 r 6, ← natD0 r 7, ← boolD r 8⟩
    untracked := untr.contains, isTex := texs.contains
    fenceUpd := ← rows j "fence_updates" fev, fenceWait := ← rows j "fence_waits" fev
    signals := ← rows j "signals" evc, waits := ← rows j "waits" evc
    hostEv := ← rows j "host_events" hev, hostSig := ← rows j "host_signals" hev
    mlx := ← rows j "mlx" fun r => do pure ⟨← natAt r 0, ← boolAt r 1, ← optAt r 2, ← optAt r 3, ← optAtD r 4⟩
    calls := ← qrows j "icb_calls" fun r => do pure ⟨← natAt r 0, ← natAt r 1, ← natAt r 2⟩
    qBarriers := ← qrows j "q_barriers" fun r => do
      pure ⟨← natAt r 0, ← natAt r 1, ← natAt r 2, ← boolAt r 3, ← natAt r 4, ← natAt r 5, ← natAt r 6⟩
    qSignals := ← qrows j "q_signals" qevc, qWaits := ← qrows j "q_waits" qevc }
  return (t, fun o u => mwl.contains (o.n, u))

def tierS : Tier → String
  | .none => "none" | .suspect => "suspect" | .definite => "definite" | .confirmed => "confirmed"

def relS : Rel → String
  | .concurrent => "concurrent-encoder" | .partialBarrier => "concurrent-encoder-partial-barrier"
  | .crossEncoder => "cross-encoder" | .crossEncoderMtl4 => "cross-encoder-mtl4"
  | .crossCB => "cross-command-buffer" | .crossQueue => "cross-queue"
  | .crossQueueTracked => "cross-queue-tracked" | .icbCall => "icb-call"

def verdictS : Verdict → String | .ordered => "o" | .serialized => "s" | .unordered => "u"

def byteOf (r : Json) : Except String Byte := do
  pure ⟨← natAt r 0, ← natAt r 1, ← natAt r 2, ← natAt r 3, ← natAt r 4, ← natAt r 5, ← boolAt r 6,
    ← boolAt r 7, ← natAt r 8, ← natAt r 9, ← natAt r 10, ← natAt r 11, ← natAt r 12, ← natAt r 13,
    ← natAt r 14, ← natAt r 15⟩

def tierAt (r : Json) (i : Nat) : Except String Tier := do
  match ← (← r.getArrVal? i).getStr? with
  | "none" => pure .none | "suspect" => pure .suspect | "definite" => pure .definite | "confirmed" => pure .confirmed
  | t => throw s!"tier {t}"

def ctxOf (j : Json) : Except String Ctx := do
  let flag (k : String) : Except String Bool := (·.getD false) <$> optOf (j.getObjValD k) Json.getBool?
  pure ⟨← qrows j "blits" Json.getNat?, ← qrows j "icb" Json.getNat?,
    ← flag "mtl4", ← flag "efault", ← flag "opaque"⟩

def bufRangesOf (j : Json) : Except String (List AIRLean.HeapAlias.BufRange) :=
  qrows j "buf_ranges" fun r => do
    pure ⟨← natAt r 0, ← natAt r 1, ← natAt r 2, ← natAt r 3, ← natAt r 4, ← natAt r 5, ← boolAt r 6, ← boolAt r 7⟩

end AIRLean.Hazard.TraceParse
