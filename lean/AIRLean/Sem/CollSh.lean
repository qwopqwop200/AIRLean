import AIRLean.Sem.Shadow
import AIRLean.Sem.Combine

/-!
# The lane shadows of SIMD-group collectives

Computes per-lane result shadows for reductions, scans, votes, shuffles, fills, and
`simdgroup_matrix_8x8_multiply_accumulate`.
-/

namespace AIRLean.Sem.CollSh
open AIRLean.IR AIRLean.Sem AIRLean.Sem.Shadow

def comb (a b : Sh) : Sh :=
  if a.isExact && a.bad.isNone then b else if b.isExact && b.bad.isNone then a else a.join b

def moves : Group.CollKind → Bool
  | .reduce .. | .scan .. | .any | .all | .ballot _ | .activeMask _ | .isFirst | .sync | .mma _ => false
  | _ => true

def srcIds (cs : List (Nat × (Group.Coll × Array Val))) : R (Array Group.Out) :=
  let fill := cs.any fun (_, c, _) => c.kind matches .fillUp _ | .fillDown _
  Group.combine (cs.map fun (j, c, a) =>
    let a := a.set! 0 (.int 32 (j % Group.SIMD).toUInt64)
    (j, c, if fill then a.set! 1 (.int 32 (64 + j % Group.SIMD).toUInt64) else a))

def collShs (c : Group.Coll) (line : Nat) (vlen : Option Nat)
    (act : Array (Option (Array Shd × Bool))) (ids : Array Group.Out) : Array Shd := Id.run do
  let W := if c.quad then 4 else Group.SIMD
  let opnd (l i : Nat) : Shd := match act[l]? with | some (some (s, _)) => s.getD i .exact | _ => .exact
  let on (l : Nat) : Bool := match act[l]? with | some (some _) => true | _ => false
  let ptOf (l : Nat) : Bool := match act[l]? with | some (some (_, p)) => p | _ => false
  let mut out : Array Shd := Array.replicate Group.SIMD .exact
  match c.kind with
  | .sync | .activeMask _ | .isFirst => return out
  | .mma _ =>
    let n := vlen.getD 2
    let anyPt := (List.range Group.SIMD).any fun l => on l && ptOf l
    let mark (k : Kind) (t : Bool := false) : Shd := .one { bad := some { kind := k, line, taint := t } }
    if (List.range Group.SIMD).any (!on ·) then
      let s : Shd := .many (Array.replicate n (mark .inactive anyPt))
      return (List.range Group.SIMD).foldl (fun o l => if on l then o.set! l s else o) out
    let x0 := (List.range Group.SIMD).foldl (fun a l =>
      (List.range 3).foldl (fun a i => let s := opnd l i; comb (comb a (s.get 0).summary) (s.get 1).summary) a) {}
    let x := if anyPt then x0.raise else x0
    return Array.replicate Group.SIMD (.many (#[Shd.one x, .one x] ++ Array.replicate (n - 2) (mark .undef)))
  | .reduce .. | .any | .all | .ballot _ =>
    for gi in [0:Group.SIMD / W] do
      let lanes := (List.range' (gi * W) W).filter on
      let s0 : Sh := lanes.foldl (fun a k => comb a (opnd k 0).summary) {}
      let s : Shd := .one (if lanes.any ptOf then s0.raise else s0)
      for l in lanes do out := out.set! l s
    return out
  | .scan _ _ incl =>
    for gi in [0:Group.SIMD / W] do
      let mut acc : Sh := {}
      for l in (List.range' (gi * W) W).filter on do
        let excl := acc; let op := (opnd l 0).summary
        acc := comb acc (if ptOf l then op.raise else op)
        out := out.set! l (.one (if incl then acc else excl))
    return out
  | k =>
    let fill := k matches .fillUp _ | .fillDown _
    for l in [0:Group.SIMD] do
      if !on l then continue
      let pt := ptOf l
      let ish : Sh := if fill then comb (opnd l 2).summary (opnd l 3).summary
        else if k matches .broadcastFirst then {} else (opnd l 1).summary
      let o := ids.getD l default
      let s : Shd := if o.inactive then
          let constFill := match o.val with | .int _ v => v.toNat ≥ 64 | _ => false
          let b : Bad := { kind := .inactive, line, taint := !ish.bitsExact || pt || constFill }
          match vlen with
          | some n => .many (Array.replicate n (.one { lvl := ish.lvl, bad := some b }))
          | none => .one { lvl := ish.lvl, bad := some b }
        else
          let (src, i) := match o.val with
            | .int _ v => if v.toNat ≥ 64 then (v.toNat - 64, 1) else (v.toNat, 0) | _ => (l, 0)
          let ss := opnd src i; let ss := if ptOf src then ss.raise else ss
          if ish.isExact && ish.bad.isNone then ss else .one (comb ss.summary ish)
      out := out.set! l s
    return out

end AIRLean.Sem.CollSh
