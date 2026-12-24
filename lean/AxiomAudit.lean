import Lean
import AIRLean

/-!
# Axiom audit (CI, `.github/workflows/lean.yml`; `tests/lean/test_lean.py::test_axiom_audit`)

`lake env lean AxiomAudit.lean` (in `lean/`) fails unless

1. every theorem listed in `#audit_axioms` below exists and depends only on the allowed axioms, and
2. every safe constant defined in the library modules (`AIRLean` and `AIRLean.*`, including
   `LeanEval.*` and `MonitorCheck.*` namespaces defined under `AIRLean.Sem.*`: theorems,
   definitions, inductive types) depends on no axiom beyond `propext`, `Classical.choice` and
   `Quot.sound`.

So a `sorry` (`sorryAx`), a `native_decide` or `bv_decide` proof (`Lean.ofReduceBool`,
`Lean.trustCompiler`) or a new `axiom` anywhere in the library fails it, as does a listed
theorem that was renamed or removed. No file may use Mathlib (none does since 2026-12-13); the
audit allows only the three axioms everywhere and rejects any library constant marked `unsafe`,
`extern`, `implemented_by`, or `csimp`. Add each new theorem of `docs/lean.md`'s table to the
list.
-/

open Lean Elab Command

namespace AxiomAudit

def allowed : NameSet := NameSet.empty |>.insert ``propext |>.insert ``Classical.choice |>.insert ``Quot.sound

structure AuditState where
  memo : Std.HashMap Name NameSet := {}
  index : Std.HashMap Name Nat := {}
  onStack : Std.HashSet Name := {}
  stack : Array Name := #[]
  acc : Std.HashMap Name NameSet := {}
  nextIdx : Nat := 0

/-- Tarjan SCC traversal computing the transitive axioms of every constant reachable from `n`.
Every constant in a strongly connected component (such as an inductive type and its constructors)
receives the full union of axioms reachable from that component in `memo`. -/
private partial def visitScc (env : Environment) (n : Name) : StateM AuditState Nat := do
  let st ← get
  let idx := st.nextIdx
  set { st with
    nextIdx := idx + 1
    index := st.index.insert n idx
    onStack := st.onStack.insert n
    stack := st.stack.push n }
  let uses (e : Expr) : NameSet := e.getUsedConstantsAsSet
  let deps : NameSet := match env.find? n with
    | some (.axiomInfo _) => {}
    | some (.defnInfo v) => (uses v.type).append (uses v.value)
    | some (.thmInfo v) => (uses v.type).append (uses v.value)
    | some (.opaqueInfo v) => (uses v.type).append (uses v.value)
    | some (.inductInfo v) => v.ctors.foldl (·.insert ·) (uses v.type)
    | some (.recInfo rv) => rv.rules.foldl (fun acc r => acc.append (uses r.rhs)) (uses rv.type)
    | some ci => uses ci.type
    | none => {}
  let mut s : NameSet := if (env.find? n matches some (.axiomInfo _)) then NameSet.empty.insert n else {}
  let mut low := idx
  for m in deps do
    let st ← get
    if let some ms := st.memo[m]? then
      s := s.append ms
    else if st.onStack.contains m then
      low := min low (st.index.getD m idx)
    else
      let mLow ← visitScc env m
      low := min low mLow
      if let some ms := (← get).memo[m]? then
        s := s.append ms
  modify fun st => { st with acc := st.acc.insert n s }
  if low == idx then
    let mut st ← get
    let mut sccAxioms : NameSet := {}
    let mut members : Array Name := #[]
    while !st.stack.isEmpty do
      let u := st.stack.back!
      let uAx := st.acc.getD u {}
      st := { st with
        stack := st.stack.pop
        onStack := st.onStack.erase u
        acc := st.acc.erase u }
      sccAxioms := sccAxioms.append uAx
      members := members.push u
      if u == n then break
    let mut memo := st.memo
    for u in members do
      memo := memo.insert u sccAxioms
    set { st with memo }
  return low

/-- The axioms constant `n` depends on, memoised across calls (one traversal for the whole
library). -/
def axiomsOf (env : Environment) (n : Name) : StateM AuditState NameSet := do
  if let some s := (← get).memo[n]? then return s
  discard (visitScc env n)
  return (← get).memo.getD n {}

def bad (s : NameSet) : List Name := s.toList.filter (!allowed.contains ·)

/-- The only permitted `regularInitAttr` (`initialize`) declarations in `AIRLean.*` are the 4 pure
runtime `IO.Ref` caches (which `StatementsAudit.lean`'s `TrustedClosure` proves are unreachable
from any user-written `AIRLean.*` theorem). Any other `initialize` or any codegen hook fails. -/
def allowedRuntimeInitCaches : NameSet :=
  NameSet.empty
    |>.insert `AIRLean.Symb.Search.dumped
    |>.insert `LeanEval.airCache
    |>.insert `LeanEval.prepCache
    |>.insert `AIRLean.Verdict.AirInfo.cache

/-- Audit the 6 Lean 4 codegen-hook `PersistentEnvExtension`s across all modules matching `modPred`:
`exportAttr.ext`, `regularInitAttr.ext`, `builtinInitAttr.ext`, `Compiler.LCNF.passManagerExt`,
`Compiler.LCNF.Simp.ConstantFold.folderExt`, and `Compiler.LCNF.postponedCompileDeclsExt`. -/
def auditCodegenHooks (env : Environment) (modPred : Name → Bool)
    (allowRuntimeInit : Bool := false) : Array String := Id.run do
  let mut errs : Array String := #[]
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless modPred mod do continue
    for (decl, _) in Lean.exportAttr.ext.getModuleEntries env i do
      errs := errs.push s!"{decl} (in {mod}): has export attribute"
    for (decl, _) in Lean.regularInitAttr.ext.getModuleEntries env i do
      let isAllowedCache : Bool :=
        if allowRuntimeInit && allowedRuntimeInitCaches.contains decl then
          match env.find? decl with
          | some ci => ci.type.getAppFn.constName? == some ``IO.Ref
          | none => false
        else
          false
      unless isAllowedCache do
        errs := errs.push s!"{decl} (in {mod}): has unapproved init attribute"
    for (decl, _) in Lean.builtinInitAttr.ext.getModuleEntries env i do
      errs := errs.push s!"{decl} (in {mod}): has builtin_init attribute"
    for decl in Lean.Compiler.LCNF.passManagerExt.getModuleEntries env i do
      errs := errs.push s!"{decl} (in {mod}): registers LCNF compiler pass"
    for entry in Lean.Compiler.LCNF.Simp.ConstantFold.folderExt.getModuleEntries env i do
      errs := errs.push s!"{entry.declName} (in {mod}): registers LCNF constant folder"
    for entry in Lean.Compiler.LCNF.postponedCompileDeclsExt.getModuleEntries env i do
      if entry.declNames.isEmpty then
        errs := errs.push s!"{mod}: has postponed LCNF compilation entry"
      else
        for decl in entry.declNames do
          errs := errs.push s!"{decl} (in {mod}): has postponed LCNF compilation entry"
  return errs

/-- Check the listed theorems, then every safe constant and codegen-hook extension of `AIRLean`. -/
elab "#audit_axioms " ids:ident* : command => do
  let env ← getEnv
  let mut st : AuditState := {}
  let mut errs : Array String := #[]
  for id in ids do
    let n := id.getId
    unless env.contains n do
      errs := errs.push s!"{n}: no such constant"
      continue
    let (s, st') := (axiomsOf env n).run st
    st := st'
    if !(bad s).isEmpty then errs := errs.push s!"{n}: depends on {bad s}"
  let csimpState := Lean.Compiler.CSimp.ext.getState env
  let lib := fun (mod : Name) => mod == `AIRLean || (`AIRLean).isPrefixOf mod
  let mut checked := 0
  for (n, ci) in env.constants.map₁ do
    let some idx := env.getModuleIdxFor? n | continue
    unless lib env.header.moduleNames[idx.toNat]! do continue
    if ci.isUnsafe then
      errs := errs.push s!"{n}: marked unsafe"
      continue
    if Lean.isExtern env n then
      errs := errs.push s!"{n}: has extern attribute"
    if (Lean.Compiler.getImplementedBy? env n).isSome then
      errs := errs.push s!"{n}: has implemented_by attribute"
    if csimpState.map.contains n || csimpState.thmNames.contains n then
      errs := errs.push s!"{n}: has csimp attribute"
    let (s, st') := (axiomsOf env n).run st
    st := st'
    checked := checked + 1
    if !(bad s).isEmpty then errs := errs.push s!"{n}: depends on {bad s}"
  for e in auditCodegenHooks env lib (allowRuntimeInit := true) do
    errs := errs.push e
  if errs.isEmpty then
    logInfo m!"axiom audit: {ids.size} listed theorems and {checked} library constants use only propext, Classical.choice, Quot.sound"
  else
    throwError m!"axiom audit: {errs.size} failure(s):\n{"\n".intercalate (errs.toList.take 50)}"

end AxiomAudit

#audit_axioms
  AIRLean.Epoch.final_unique
  AIRLean.Epoch.seq_sound
  AIRLean.Phases.phased_det
  AIRLean.Atomics.atomic_final_unique
  AIRLean.Atomics.AOp.comm
  AIRLean.Atomics.rmw_old_values_differ
  AIRLean.Barriers.barrier_progress
  AIRLean.Barriers.barrier_deadlock
  AIRLean.Barriers.reach_apple_iff
  AIRLean.CmdOrder.definite_sound
  AIRLean.CmdOrder.ordered_complete
  AIRLean.CmdOrder.eventsMonotonicB_host
  AIRLean.CmdOrder.m4BarrierBetween_single
  AIRLean.CmdOrder.m4BarrierBetween_trans
  AIRLean.CmdOrder.m4Direct_ordered
  AIRLean.CmdOrder.texBarrier_scope_ordered
  AIRLean.CmdOrder.texBarrier_bufferScope_insufficient
  AIRLean.HeapAlias.aliasOverlap_exact_sound
  AIRLean.HeapAlias.aliasOverlap_disjoint_none
  AIRLean.HeapAlias.aliasRaceTier_sound
  AIRLean.ApiRules.definite_sound
  AIRLean.ApiRules.excluded_status
  AIRLean.ApiRules.excluded_seen
  AIRLean.ApiRules.excluded_signal
  AIRLean.ApiRules.excluded_access
  AIRLean.ApiRules.concurrent_sound
  AIRLean.ApiRules.residency_complete
  AIRLean.ApiRules.uafRows_sound
  AIRLean.ApiRules.validationRows_sound
  AIRLean.CmdOrder.verdictFast_sound
  AIRLean.CmdOrder.acyclic_of_acyclicB
  AIRLean.CmdOrder.verdictFastCached_eq
  AIRLean.HazardRules.race_definite
  AIRLean.HazardConflict.conflict_definite
  AIRLean.HazardConflict.stepT_eq
  AIRLean.HazardConflict.scan_eq
  AIRLean.HazardCaps.capTier_strong
  AIRLean.HazardCaps.raceConfirm_confirmed
  AIRLean.HazardCaps.launchConfirm_confirmed
  AIRLean.HazardWalk.walk_sound
  AIRLean.HazardBind.mayWrite_false
  AIRLean.HazardBind.raceMode_zero
  AIRLean.HazardBind.fence_complete
  AIRLean.HazardBind.outputs_spec
  AIRLean.HazardBind.untaint_disjoint
  AIRLean.HazardBind.cutOf_disjoint
  AIRLean.KernelExtent.rows_sound
  AIRLean.HazardRules.Launch.threads_definite
  AIRLean.HazardRules.Launch.tgmem_definite
  AIRLean.HazardRules.gpu_error_confirmed
  AIRLean.HazardRules.host_definite
  AIRLean.HazardRules.unwritten_definite
  AIRLean.CmdOrder.Exact.verdictFast_ordered
  AIRLean.HazardPairs.quick_ordered
  AIRLean.HazardPairs.pairs_complete
  AIRLean.HazardPairs.hostTierW_fence
  AIRLean.Grid.grid_phased_det
  AIRLean.Grid.grid_seq_det
  AIRLean.Simd.lockstep_order
  AIRLean.SimdOrder.before_ordered
  AIRLean.SimdOrder.arms_both_orders
  AIRLean.SimdPhases.epoch_det_sg
  AIRLean.SimdPhases.phased_det_sg
  AIRLean.AccessSets.safeB_iff
  AIRLean.AccessSets.indepB_iff
  AIRLean.AccessSets.crossB_iff
  AIRLean.ErrorBounds.tree_bound
  AIRLean.FormatBounds.add_operand_mag
  AIRLean.FormatBounds.dot_any
  AIRLean.FormatBounds.norm2_bound
  AIRLean.FormatBounds.affine_chunk
  AIRLean.KernelBounds.rescaled_bound
  AIRLean.KernelBounds.rescaled_range
  AIRLean.KernelBounds.softmax_rescaled
  AIRLean.KernelBounds.rsqrt_rel
  AIRLean.KernelBounds.addmm_bound
  AIRLean.Bounds.sumBound_sound
  AIRLean.Bounds.meanBound_sound
  AIRLean.Bounds.ovfBound_sound
  AIRLean.Bounds.ovfBound_fma_sound
  AIRLean.Bounds.dotBound_sound
  AIRLean.Bounds.maskedBound_sound
  AIRLean.Bounds.qmmBound_sound
  AIRLean.Bounds.addmmBound_sound
  AIRLean.Bounds.norm2Rel_sound
  AIRLean.Bounds.rsqrtRel_sound
  AIRLean.Bounds.varBound_sound
  AIRLean.Bounds.varOvf_sound
  AIRLean.Prove.Rewrite.extract_extract
  AIRLean.Prove.Rewrite.concat_extract
  AIRLean.Prove.Rewrite.concat_ite
  AIRLean.Prove.Rewrite.fshl_shifts
  AIRLean.Prove.Rewrite.add_nsw_of
  AIRLean.Prove.Rewrite.add_nuw_of
  AIRLean.Prove.Rewrite.add_value
  AIRLean.Prove.Rewrite.sub_value
  AIRLean.Prove.prune_sound
  AIRLean.Prove.step_sim
  AIRLean.Prove.thread_sim
  AIRLean.Prove.runGroup_sim
  AIRLean.Prove.prove_sound
  AIRLean.Bounds.rescaled_sound
  AIRLean.Bounds.softmax_crude
  AIRLean.Bounds.softmaxBound_sound
  AIRLean.TaintNI.ni
  AIRLean.TaintNI.definite_fault_real
  AIRLean.TaintNI.needs_termination
  AIRLean.TaintNIFull.ni
  AIRLean.IR.CFG.closedB_iff
  AIRLean.IR.Kernel.checked_ok
  AIRLean.IR.Kernel.parseKernel_ok
  AIRLean.IR.Kernel.parseKernel_roots
  AIRLean.IR.Kernel.parseKernel_closed
  AIRLean.IR.Devirt.cases_iff
  AIRLean.Sem.Rules.ni_join
  AIRLean.Sem.Rules.badUseTier_definite
  AIRLean.Sem.Rules.oobTier_definite
  AIRLean.Sem.Rules.mulSh_exact
  AIRLean.Sem.Monitor.finding_definite_holds
  AIRLean.Sem.Finder.unboundFnd_definite
  AIRLean.Sem.FinderUnbound.null_access_definite
  AIRLean.Sem.Monitor.badUse_sound
  AIRLean.Sem.Monitor.scalarSh_refines_join
  AIRLean.Sem.Monitor.writeSh_high
  AIRLean.Progress.obe_terminates
  AIRLean.Progress.obe_hang
  AIRLean.BenignRaces.final_unique_of_agree
  AIRLean.BenignRaces.flush_sound
  AIRLean.BenignRaces.pairwise_sound
  AIRLean.BenignRaces.word_snap_unsound
  AIRLean.BenignRaces.tas_final
  AIRLean.Sem.Eval.run_add
  AIRLean.Sem.Eval.run_mono
  AIRLean.Sem.Eval.step_hook_irrelevant
  AIRLean.Sem.Eval.run_hook_irrelevant
  AIRLean.Sem.Eval.applyMoves_get
  AIRLean.Sem.Eval.applyMoves_other
  AIRLean.Sem.Eval.phi_swap
  AIRLean.Sem.struct_field_fits
  AIRLean.Sem.struct_field_aligned
  AIRLean.Sem.load_store_int
  AIRLean.Sem.load_store_float
  AIRLean.Sem.load_store_ptr
  AIRLean.Sem.store_frame
  AIRLean.Sem.access_oob_iff
  AIRLean.Sem.Int.add_eq
  AIRLean.Sem.Int.mul_eq
  AIRLean.Sem.Int.sdiv_eq
  AIRLean.Sem.Int.icmp_eq
  AIRLean.Sem.Int.rel_bitreverse
  AIRLean.Sem.Int.rel_madSat
  AIRLean.Symb.holds_of_unsat
  AIRLean.Symb.holds_of_verify
  AIRLean.Symb.holds_of_unsat_simp
  AIRLean.Symb.holds_of_check_simp
  AIRLean.Symb.holds_of_simp_imm
  AIRLean.Symb.SState.rewriteNode_ok
  AIRLean.Symb.SState.tileRule_ok
  AIRLean.Symb.Prog.simpProg_wf
  AIRLean.Symb.Prog.holds_of_simpProg
  AIRLean.Symb.Prog.prune_wf
  AIRLean.Symb.Prog.holds_of_prune
  AIRLean.Symb.Prog.optProg_sound
  AIRLean.Symb.Prog.holds_of_opt_imm
  AIRLean.Symb.Prog.holds_of_check_opt
  AIRLean.Symb.Narrow.narrow_add
  AIRLean.Symb.Narrow.narrow_mul
  AIRLean.Symb.Narrow.narrow_shl
  AIRLean.Symb.Narrow.narrow_udiv
  AIRLean.Symb.Narrow.narrow_urem
  AIRLean.Symb.Narrow.narrow_ult
  AIRLean.Symb.Narrow.narrow_ule
  AIRLean.Symb.Narrow.narrow_eq
  AIRLean.Symb.Narrow.ult_of_lt_pow
  AIRLean.Symb.Narrow.udiv_twoPow
  AIRLean.Symb.Narrow.urem_twoPow
  AIRLean.Symb.Narrow.narrow_and
  AIRLean.Symb.Narrow.narrow_or
  AIRLean.Symb.Narrow.narrow_xor
  AIRLean.Symb.Narrow.narrow_lshr
  AIRLean.Symb.Narrow.narrow_sub
  AIRLean.Symb.Narrow.narrow_slt
  AIRLean.Symb.Narrow.narrow_sle
  AIRLean.Symb.Prog.holds_of_withDivFacts
  AIRLean.Symb.Prog.holds_of_check_divFacts
  AIRLean.Symb.Prog.addFact_sound
  AIRLean.Symb.Prog.factors_ok
  AIRLean.Symb.ceilDiv_le_of_le
  AIRLean.Symb.mul_lt_of_lt_ceilDiv
  AIRLean.Symb.Prog.addCeilFact_sound
  AIRLean.Symb.Prog.addCeilMulFact_sound
  AIRLean.Symb.Search.applyM_eq
  AIRLean.Symb.Search.nodeCol_eq
  AIRLean.Symb.Search.modP_eq
  AIRLean.Symb.Search.toWq_eq
  AIRLean.Symb.SymEval.formula_sound
  AIRLean.Symb.SymEval.concrete_sound_of_check
  AIRLean.Symb.SymEval.concrete_sound_of_check_opt
  AIRLean.Symb.SymEval.concrete_sound_of_opt_imm
  AIRLean.Symb.SymEval.gepOK_concrete
  AIRLean.Symb.SymEval.privOK_concrete
  AIRLean.Verdict.violation_rule
  AIRLean.Verdict.gate_rank
  AIRLean.Verdict.measuredRules_subset
  AIRLean.Verdict.testedProfiles_rules_subset
  AIRLean.Verdict.testedProfiles_sources_subset
  AIRLean.Verdict.HardwareProfile.supports_unmeasured
  AIRLean.Verdict.hwGate_rank
  AIRLean.Verdict.hwGate_tested
  AIRLean.Verdict.hwGate_partial_caps_unverified
  AIRLean.Verdict.hwGate_untested_measured
  AIRLean.Verdict.hwGate_untested_measured_evidence
  AIRLean.Verdict.hwGate_unmeasured
  AIRLean.Verdict.known_mem
  AIRLean.Verdict.diffexec_pass
  AIRLean.Verdict.signature_far
  AIRLean.Verdict.signature_near
  AIRLean.Verdict.decide_confirmed
  AIRLean.Verdict.misConfirmed_matches
  AIRLean.Verdict.validation_confirmed
  AIRLean.Verdict.nondet_confirmed
  AIRLean.Verdict.AirFacts.atomicsOf_false
  AIRLean.Verdict.AirFacts.nondet_atomics_free
  AIRLean.Verdict.StageD.exact_element
  AIRLean.Verdict.StageD.caps_nil
  AIRLean.Verdict.StageD.atomics_cap_blocks
  AIRLean.Verdict.StageD.found_confirmed
  AIRLean.Verdict.StageD.found_exact
  AIRLean.Verdict.triage_confirmed
  AIRLean.Verdict.fill_observed
  AIRLean.Verdict.live_confirmed
  AIRLean.Verdict.Lint.findings_sound
  AIRLean.Verdict.launch_pass
  AIRLean.Verdict.gridLosses_wrap
  AIRLean.Verdict.Observed.failing_nil
  AIRLean.Verdict.Observed.confirmed_all
  AIRLean.Verdict.Observed.gpu_error_confirmed
  AIRLean.Verdict.Observed.large_stride_confirmed
  AIRLean.Verdict.Observed.large_tensor_confirmed
  AIRLean.Verdict.Observed.ggml_confirmed
  AIRLean.Verdict.FuzzGate.rule_confirmed
  AIRLean.Verdict.Lint.findings_eq_pred
  AIRLean.Verdict.Select.gridLossAxes_pass
  AIRLean.Verdict.Select.merge_strongest
  AIRLean.Verdict.Select.mergeNew_won
  AIRLean.Verdict.Select.capStrong_rank
  AIRLean.Verdict.Select.multiFill_definite
  AIRLean.Sem.RuleIdsCited.badRule_cited
  AIRLean.Sem.RuleIdsCited.raceRule_cited
  AIRLean.Sem.RuleIdsCited.decide_rule_cited
  AIRLean.Fuzz.judge_num_sound
  AIRLean.Fuzz.logCheck_sound
  AIRLean.Fuzz.expEncl_sound
  AIRLean.Fuzz.gtail
  AIRLean.Fuzz.gRun_sound
  AIRLean.Fuzz.gEncl_sound
  AIRLean.Fuzz.trOk_sound
  AIRLean.Fuzz.trEncl_sound
  AIRLean.Fuzz.gincOk_sound
  AIRLean.Fuzz.gincS_sound
  AIRLean.Fuzz.em1Ok_sound
  AIRLean.Fuzz.em1S_sound
  AIRLean.Fuzz.sqrtCheck_sound
  AIRLean.Fuzz.dotB_sound
  AIRLean.Fuzz.sumB_sound
  AIRLean.Fuzz.meanB_sound
  AIRLean.Fuzz.addmmB_sound
  AIRLean.Sem.Group.raceFree_of_table
  AIRLean.Sem.Group.loop_run
  AIRLean.Sem.Group.run_unique
  AIRLean.Sem.Group.sched_indep
  AIRLean.Sem.Group.eval_loop_run
  AIRLean.Sem.Group.eval_sched_indep
  AIRLean.Sem.FloatProof.half_bin
  AIRLean.Sem.FloatProof.mul_eq
  AIRLean.Sem.FloatProof.cvt_eq
  AIRLean.Sem.FloatProof.ofInt_eq
  AIRLean.Sem.FloatProof.roundE_sticky
  AIRLean.Sem.FloatProof.rwa_pack
  AIRLean.Sem.FloatProof.Layer.bin_eq
  AIRLean.Sem.FloatProof.Layer.bf_bin
  AIRLean.Sem.FloatProof.Add.fma_eq
  AIRLean.Sem.FloatProof.Div.sqrt_eq
  AIRLean.Sem.FloatProof.Rem.trunc_eq
  AIRLean.Sem.FloatProof.Rem.fptoi_eq
  AIRLean.Sem.FloatProof.Rem.fsat_eq
  AIRLean.Sem.FloatProof.Layer.binop_eq
  AIRLean.Sem.FloatProof.Layer.wrapBin_eq
  AIRLean.Sem.FloatProof.Layer.sqrt_eq
  AIRLean.Sem.FloatProof.Layer.fma_eq
  AIRLean.Sem.FloatProof.Apple.unpack_flush
  AIRLean.Sem.FloatProof.Apple.minmax_eq
  AIRLean.Sem.FloatProof.Apple.fcmp_eq
  AIRLean.Sem.FloatProof.Apple.saturate_eq
  AIRLean.Sem.FloatProof.Apple.fcvt_eq
  AIRLean.Sem.FloatProof.Apple.ofIntR_all
  AIRLean.Sem.FloatProof.Apple.itof_eq
  AIRLean.Sem.FloatProof.Apple.roundOp_eq
  AIRLean.Overflow.inv_sound
  AIRLean.Overflow.clean_sound
  AIRLean.Overflow.acc_exact
  AIRLean.Overflow.run_sound
  AIRLean.Coverage.full_iff
  AIRLean.Coverage.accounted
  AIRLean.Coverage.complete_iff
  AIRLean.Coverage.gap_kept
  AIRLean.Coverage.apple_split
  AIRLean.Coverage.nothing_iff
  AIRLean.Coverage.below_mono
  AIRLean.Coverage.runFacts_sel
  AIRLean.Coverage.appleReplayed_replayed
  AIRLean.AccessSets.mem_badU
  AIRLean.AccessSets.mem_badD
  AIRLean.Sem.Group.badU_nil_iff
  AIRLean.Phases.phased_detL
  AIRLean.Sem.Group.sched_indepL
  AIRLean.Sem.Group.raceFreeL_of_table
  AIRLean.CmdOrder.verdictFast_eq
  AIRLean.CmdOrder.edge_ge
  AIRLean.CmdOrder.keysUnique_of
  AIRLean.Sem.Int.V.binop_eq
  AIRLean.Sem.Int.V.icmpV_eq
  AIRLean.Sem.Int.V.lift_vec
  AIRLean.Sem.Int.V.intrinsic_llvm
  AIRLean.Overflow.binInt_spec
  AIRLean.Overflow.ring_nsw
  AIRLean.Overflow.gepWith_spec
  AIRLean.Overflow.castRV_spec
  AIRLean.Overflow.cmp_eval
  AIRLean.Overflow.minmax_spec
  AIRLean.Overflow.applyMoves_get
  AIRLean.Nan.add_fin0
  AIRLean.Nan.div_nan
  AIRLean.Nan.pack_nan
  AIRLean.Nan.lane_cls
  AIRLean.Nan.birth_impossible
  AIRLean.Nan.birth_cause
  AIRLean.Nan.origin_named
  AIRLean.Nan.judge_clean
  AIRLean.Nan.judge_output
  AIRLean.Nan.site_reported
  AIRLean.Check.Replay.judge_confirmed
  AIRLean.Check.Replay.unknown_freeze
  AIRLean.Check.Replay.unknown_approx
  AIRLean.Check.Replay.unknownHook_mono
  AIRLean.Check.Race.hb_char
  AIRLean.Check.Race.noBarB_spec
  AIRLean.Check.Race.racy_unordered
  AIRLean.Check.Race.judge_confirmed
  AIRLean.Check.Replay.judgeBarrier_confirmed
  AIRLean.Check.Replay.judgeSimdBarrier_confirmed
  AIRLean.Check.Replay.judgeTexRace_confirmed
  AIRLean.Check.Replay.judgeMisaligned_confirmed
  AIRLean.Check.Replay.judgeTensorScope_confirmed
  AIRLean.Check.Replay.judgeTensorUniform_confirmed
  AIRLean.Check.Replay.judgeDiff_confirmed
  AIRLean.Check.Replay.slotAt_load
  AIRLean.Check.Replay.aliasLoc_view
  AIRLean.Check.Replay.aliasLoc_out
  AIRLean.Check.Replay.aliasMem_load
  AIRLean.Check.Replay.judgeStale_confirmed
  AIRLean.Check.Replay.mmaUnknown_elems
  AIRLean.Check.Replay.judgeRace_confirmed
  AIRLean.Check.Replay.unknownLoads_load
  AIRLean.Check.Replay.approxOps_udiv
  AIRLean.Check.Replay.approxOps_denormal
  AIRLean.Check.Replay.judgeRace_refuted
  AIRLean.Check.PoisonBranch.step_pure
  AIRLean.Check.PoisonBranch.joinLeaf_self
  AIRLean.Check.PoisonBranch.joinLeaf_cases
  AIRLean.Check.PoisonBranch.joinLanes_get
  AIRLean.Check.PoisonBranch.join_cases
  AIRLean.Check.Relaxed.hb_fwd
  AIRLean.Check.Relaxed.eco_fwd
  AIRLean.Check.Relaxed.coherent
  AIRLean.Check.Relaxed.atomicity
  AIRLean.Check.Relaxed.hb_relaxed
  AIRLean.Check.Relaxed.judge_relaxed
  AIRLean.Phases.star_istart
  AIRLean.Phases.raceFree_suffix
  AIRLean.Phases.run_istart
  AIRLean.Phases.exec_raceFree
  AIRLean.Sem.Group.loop_raceFree_all
  AIRLean.Sem.Group.tableExclB_iff
  AIRLean.Check.Texture.texel_known
  AIRLean.Check.Texture.answer_none
  AIRLean.Check.Texture.access_write
  AIRLean.Check.Texture.exactLanes_uint
  AIRLean.Sem.MonitorSound.mstep_o
  AIRLean.Sem.MonitorSound.join_bitsExact
  AIRLean.Sem.MonitorSound.ni_bits
  AIRLean.Sem.MonitorSound.resSh_refines_bits
  AIRLean.Sem.MonitorSound.scalarSh_refines_bits
  AIRLean.Sem.MonitorSound.mulSh_bitsExact
  AIRLean.Sem.MonitorSound.fmaSh_bitsExact
  AIRLean.Sem.MonitorSound.freeze_refines_bits
  AIRLean.Sem.MonitorSound.finding_definite_bits
  AIRLean.Sem.MonitorSound.gepOob_join_uninit
  AIRLean.Sem.MonitorSound.join_tagAgree
  AIRLean.Sem.MonitorSound.approx_tagAgree
  AIRLean.Sem.MonitorSound.badUse_tag
  AIRLean.Sem.FinderSound.accessFnd_definite
  AIRLean.Sem.FinderSound.nullFnd_definite
  AIRLean.Sem.FinderSound.rawAcc_suspect
  AIRLean.Sem.FinderSound.misFnd_definite
  AIRLean.Sem.FinderSound.texFnd_oob_suspect
  AIRLean.Sem.FinderSound.texFnd_race_definite
  AIRLean.Sem.FinderSound.conv_definite
  AIRLean.Sem.FinderSound.add1_defOK
  AIRLean.Sem.FinderSound.add_defOK
  AIRLean.Sem.FinderSound.addAll_defOK
  AIRLean.Sem.FinderSound.sharedAcc_eq_some
  AIRLean.Sem.FinderSound.sharedAcc_replay
  AIRLean.Sem.FinderSound.act_fault
  AIRLean.Sem.FinderSound.act_stop
  AIRLean.Sem.FinderSoundSh.partShadow_bitsExact
  AIRLean.Sem.FinderSoundSh.partVal_agree
  AIRLean.Sem.FinderSoundSh.partVal_trunc
  AIRLean.Sem.FinderSoundSh.partVal_and
  AIRLean.Sem.FinderSoundSh.partVal_lshr
  AIRLean.Sem.FinderSoundSh.partOp_trunc
  AIRLean.Sem.FinderSoundSh.partOp_and
  AIRLean.Sem.FinderSoundSh.partOp_lshr
  AIRLean.Sem.FinderSoundSh.taintOne_not_bitsExact
  AIRLean.Sem.FinderSoundSh.ptrSh_not_bitsExact
  AIRLean.Sem.FinderSoundSh.racySh_not_bitsExact
  AIRLean.Sem.FinderSoundSh.raise_not_bitsExact
  AIRLean.Sem.FinderSoundSh.schedDep_rmw
  AIRLean.Sem.FinderSoundSh.untie_lane
  AIRLean.Sem.FinderSoundSh.untie_spec
  AIRLean.Prove.groupsFrom_runs
  AIRLean.Prove.gatherSel_ok
  AIRLean.Prove.eqImm_val
  AIRLean.Check.gaPtr_raw
  AIRLean.Check.gaAddr_some
  AIRLean.Sem.MonitorAddr.gaSubst_ptr
  AIRLean.Sem.MonitorAddr.comb_clean
  AIRLean.Sem.MonitorAddr.matAddrSh_clean
  AIRLean.Sem.MonitorAddr.unknownLvl_inexact
  AIRLean.Sem.MathTab.ops_untabled
  AIRLean.Sem.MathTab.ops_tabled
  AIRLean.Sem.SpecUlp.ordKey_ofOrdKey
  AIRLean.Sem.SpecUlp.ordKey_le_top
  AIRLean.Sem.SpecUlp.ordKey_stepDown_le
  AIRLean.Sem.SpecUlp.ordKey_le_stepUp
  AIRLean.Sem.SpecUlp.enclose_mem
  AIRLean.Sem.SpecUlp.fcmpIv_olt_sound
  AIRLean.Sem.SpecUlp.fcmpIv_ogt_sound
  AIRLean.Sem.SpecUlp.fcmpIv_ole_sound
  AIRLean.Sem.SpecUlp.fcmpIv_oge_sound
  AIRLean.Sem.SpecUlp.fcmpIv_overlap_none
  AIRLean.Sem.SpecUlp.ordKey_neg
  AIRLean.Sem.SpecUlp.fnegIv_sound
  AIRLean.Sem.SpecUlp.combineCorners_mem
  AIRLean.Sem.SpecUlp.fbinIv_corners_sound
  AIRLean.Sem.SpecUlp.fbinIv_rejects_fast
  AIRLean.Sem.SpecUlp.truncI_mono
  AIRLean.Sem.SpecUlp.fptoiIv_sound
  AIRLean.Sem.Texture.texel_exact
  AIRLean.Sem.Texture.readSh_false
  AIRLean.Sem.Texture.decode_uint
  AIRLean.Sem.Texture.store_uint
  AIRLean.Sem.Paged.flat_get
  AIRLean.Sem.Paged.flat_setByte
  AIRLean.Sem.Paged.get_touch
  AIRLean.Sem.Paged.mem_segs
  AIRLean.Sem.Paged.segs_covers
  AIRLean.Sem.Sparse.flat_store
  AIRLean.Sem.Sparse.load_eq
  AIRLean.Sem.Sparse.allInit_eq
  AIRLean.Sem.Sparse.get_touch
  AIRLean.Fuzz.treeU
  AIRLean.Fuzz.totalU
  AIRLean.Fuzz.gUp_ge
  AIRLean.Fuzz.dotU_sound
  AIRLean.Fuzz.sumU_sound
  AIRLean.Fuzz.meanU_sound
  AIRLean.Overflow.run_ni
  AIRLean.Overflow.definite_sound
  AIRLean.Overflow.inlineCalls_zero_depth
  AIRLean.Overflow.inlineCalls_preserves_kernels
  AIRLean.Overflow.inlineCalls_preserves_globals
  AIRLean.Overflow.inlineCalls_other_fn
  AIRLean.Nan.site_exact
  AIRLean.Nan.loses_iff
  AIRLean.HazardRules.raceWhy_holds
  AIRLean.HazardRules.raceWhy_some
  AIRLean.HazardRules.hostWhy_holds
  AIRLean.HazardRules.hostWhy_some
  AIRLean.Check.AccessList.items_of_zipAll
  AIRLean.Check.AccessList.move_step
  AIRLean.Check.AccessList.loop_adds
  AIRLean.Check.AccessList.items_loop
  AIRLean.Sem.EvalModel.evalSem_ok
  AIRLean.Sem.EvalModel.regions_ok
  AIRLean.Sem.EvalModel.rootsOKB_iff
  AIRLean.Sem.EvalModel.eval_step_sim
  AIRLean.Sem.EvalModel.eval_run_reach
  AIRLean.Sem.EvalModel.eval_ni_bits
  AIRLean.Sem.EvalModel.eval_ni_concrete
  AIRLean.Sem.ShadowSound.shd_clean_bitsExact
  AIRLean.Sem.ShadowSound.shd_summary_bitsExact
  AIRLean.Sem.ShadowSound.shd_map_not_bitsExact
  AIRLean.Sem.ShadowSound.shd_raise_not_bitsExact
  AIRLean.Sem.ShadowSound.shd_approx_not_bitsExact
  AIRLean.Sem.ShadowSound.shd_join_bitsExact
  AIRLean.Sem.ShadowSound.markNew_bitsExact
  AIRLean.Sem.ShadowSound.opSh_bitsExact
  AIRLean.Sem.ShadowSound.freezeSh_bitsExact
  AIRLean.Sem.ShadowSound.selectSh_agree
  AIRLean.Sem.ShadowSound.extractElementSh_agree
  AIRLean.Sem.ShadowSound.insertElementSh_agree
  AIRLean.Sem.ShadowSound.shuffleSh_agree
  AIRLean.Sem.ShadowSound.extractValueSh_agree
  AIRLean.Sem.ShadowSound.insertValueSh_agree
  AIRLean.Sem.ShadowSound.opndCode_lt4
  AIRLean.Sem.ShadowSound.fastLvl_spec
  AIRLean.Sem.FinderSoundSh.partOp_ashr
  AIRLean.Sem.FinderSoundSh.partVal_ashr
  AIRLean.Sem.MemShadowSound.byteAt_fillBytes
  AIRLean.Sem.MemShadowSound.byteAt_setBytes
  AIRLean.Sem.MemShadowSound.scanBytes_spec
  AIRLean.Sem.MemShadowSound.pagedScan_spec
  AIRLean.Sem.MemShadowSound.pagedSet_spec
  AIRLean.Sem.MemShadowSound.memSh_store_byte
  AIRLean.Sem.MemShadowSound.memSh_load_bitsExact
  AIRLean.Sem.MemShadowSound.memSh_exactIn_iff
  AIRLean.Sem.MemShadowSound.memSh_taint_inexact
  AIRLean.Sem.MemShadowSound.memSh_store_load_bitsExact
  AIRLean.Sem.MemShadowSound.leafFast_eq_load
  AIRLean.Sem.MemShadowSound.loadSh_bitsExact
  AIRLean.Sem.MemShadowSound.storeSh_sound
  AIRLean.Sem.MemShadowSound.callWrites_sound
  AIRLean.Sem.MemShadowSound.collShs_reduce_bitsExact
  AIRLean.Sem.MemShadowSound.collShs_scan_bitsExact
  AIRLean.Sem.MemShadowSound.collShs_mma_bitsExact
  AIRLean.Sem.FinderSound.hzRec_sets
  AIRLean.Sem.FinderSound.hzRec_mono
  AIRLean.Sem.FinderSound.hzRec_exact_bit
  AIRLean.Sem.FinderSound.access_hzRec
  AIRLean.Sem.FinderSound.flush_defOK
  AIRLean.Sem.FinderSound.finalize_defOK
  AIRLean.Sem.FinderSound.barrierCheck_defOK
  AIRLean.Sem.FinderSound.simdBarCheck_defOK
  AIRLean.Sem.FinderSound.tport_hz_mono
  AIRLean.Sem.FinderSound.runTgStep_defOK
  AIRLean.Sem.FinderSound.runTgStep_hz_mono
  AIRLean.Sem.FinderSound.runTg_defOK
  AIRLean.Sem.FinderSound.runTg_hz_mono
  AIRLean.Verdict.Seal.verifySeals_ok
  AIRLean.Verdict.Seal.verifySeals_empty_rejects
  AIRLean.Verdict.Seal.verifySeals_confirmed_needs_confirmed
  AIRLean.Verdict.Observed.harness_confirmed
  AIRLean.Verdict.Observed.call_order_confirmed
  AIRLean.Verdict.Observed.non_interference_confirmed
  AIRLean.Verdict.Observed.layout_replay_confirmed
  AIRLean.Verdict.Observed.random_invariant_confirmed
  AIRLean.Verdict.Observed.ggml_exact_confirmed
  AIRLean.Verdict.BuildFail.build_fail_definite_requires_non_apple_and_exit
  AIRLean.Verdict.BuildFail.build_fail_recovered_is_suspect
  AIRLean.Fuzz.decideExact_confirmed_ne
  AIRLean.Fuzz.decideIntList_confirmed_not_mem
  AIRLean.Fuzz.special_confirmed_ne
  AIRLean.Verdict.SentinelLint.ofFunction_sound
  AIRLean.Verdict.KernelIdentity.match_is_clean
  AIRLean.Verdict.KernelIdentity.lazy_never_definite
  AIRLean.Verdict.KernelIdentity.ambiguous_never_definite
  AIRLean.Verdict.KernelIdentity.definite_sound
  LeanEval.parSeqAgree_findings_eq
  LeanEval.hasDefinite_implies_needsSeqRecheck
  LeanEval.recheckParVerdict_needs_agreed
  LeanEval.recheckParVerdict_definite_agreed
  LeanEval.recheckParVerdict_unrechecked_no_definite
  MonitorCheck.run_add_definite_mono
  MonitorCheck.run_add_definite_requires_definite
  MonitorCheck.jsonOf_error_not_ok
  AIRLean.Verdict.Trust.forFinding_decider_nonempty
  AIRLean.Verdict.Trust.forFinding_theorems_nonempty
  AIRLean.Rec.DeciderCert.fuzzVerdict_verified_iff
  AIRLean.Rec.DeciderCert.observedVerdict_verified_iff
  AIRLean.Rec.DeciderCert.tierAllowed_iff
  AIRLean.Rec.DeciderCert.checkFuzz_verified
  AIRLean.Rec.DeciderCert.checkFuzzWithSeal_sound
  AIRLean.Rec.DeciderCert.checkObserved_verified
  AIRLean.Rec.DeciderCert.checkApiPure_verified
  AIRLean.Rec.DeciderCert.checkHazard_verified
  AIRLean.Rec.DeciderCert.checkOverflowPure_verified
  AIRLean.Rec.Cert.inputBindingOk_sound
  AIRLean.Rec.Cert.tierFieldOk_v2_sound
  AIRLean.Rec.Cert.metallibBitcodeRequiredOk_v2_sound
  AIRLean.Rec.Cert.extentEntryDiffer_v2_missing
  AIRLean.Rec.Sha256Proof.ch_eq
  AIRLean.Rec.Sha256Proof.maj_eq
  AIRLean.Rec.Sha256Proof.rotr_spec
  AIRLean.Rec.Sha256Proof.word_big_endian
  AIRLean.Rec.Sha256Proof.toBytes_size
  AIRLean.Rec.Sha256Proof.finish_size
  AIRLean.Rec.Sha256Proof.hash_size
  AIRLean.Rec.Sha256Proof.hexDigit_valid
  AIRLean.Rec.Sha256Proof.block_eq_compressWords
  AIRLean.Rec.Sha256Proof.nist_empty_block
  AIRLean.Rec.Sha256Proof.nist_abc_block
  AIRLean.Rec.Sha256Proof.nist_448bit_blocks
  AIRLean.Sem.PackedFloat.fp4E2M1_roundtrip
  AIRLean.Sem.PackedFloat.fp8E4M3_finite_roundtrip
  AIRLean.Sem.PackedFloat.fp8E5M2_nonnan_roundtrip
  AIRLean.Sem.PackedFloat.fp8UE8M0_nonnan
  AIRLean.Sem.PackedFloat.fp4E2M1_rtz_roundtrip
  AIRLean.Sem.PackedFloat.fp8E4M3_finite_rtz_roundtrip
  AIRLean.Sem.PackedFloat.fp8E5M2_nonnan_rtz_roundtrip
  AIRLean.Sem.PackedFloat.fp8E5M2_finite_sat_roundtrip
  AIRLean.Sem.PackedFloat.fp8E4M3_inf_saturates
  AIRLean.Sem.PackedFloat.fp8E5M2_inf_saturates
  AIRLean.Sem.PackedFloat.fp4E2M1_inf_saturates
  AIRLean.Sem.PackedFloat.fp8UE8M0_mx_scale_positive_finite
  AIRLean.Sem.PackedFloat.fp4E2M1_mx_plane_nibble_roundtrip
  AIRLean.Rec.Sha256Proof.nist_896bit_blocks
  AIRLean.Rec.unshuffle4_shuffle4
  AIRLean.Prove.IntObl.call_expect
  AIRLean.Prove.IntObl.call_clamp
  AIRLean.Prove.IntObl.call_minmax3
  AIRLean.Prove.IntObl.call_air_abs
  AIRLean.Prove.IntObl.call_abs_diff
  AIRLean.Check.Replay.judgeNonResident_confirmed
  AIRLean.Check.Replay.judgeNonResident_refuted
  AIRLean.Check.Replay.proveCycleLoop_confirmed
  AIRLean.Check.Replay.proveCycleReplay_confirmed
  AIRLean.Sem.Tensor.TProg.exec_preserves
  AIRLean.Sem.Tensor.anyCall_preserves
  AIRLean.Sem.Tensor.runMatmul_preserves
  AIRLean.Sem.Tensor.runConv_preserves
  AIRLean.Sem.FinderSoundFnext.isFinderDefRule_in_ruleIdList
  AIRLean.Sem.FinderSoundFnext.elemLoad_fndOK
  AIRLean.Sem.FinderSoundFnext.elemStore_fndOK
  AIRLean.Sem.FinderSoundFnext.elemPrivLoad_fndOK
  AIRLean.Sem.FinderSoundFnext.elemPrivStore_fndOK
  AIRLean.Sem.FinderSoundFnext.fnextFuel_resOK
  AIRLean.Sem.FinderSoundFnext.fnext_resOK
  AIRLean.Sem.FinderSound.tport_defOK
  AIRLean.Sem.FinderSound.tensorStep_hz_mono
  AIRLean.Sem.FinderSound.tensorRun_hz_mono
  AIRLean.Sem.FinderSound.tensorStep_defOK
  AIRLean.Sem.FinderSound.tensorRun_defOK
  AIRLean.Fuzz.ivPlus_mem
  AIRLean.Fuzz.ivNeg_mem
  AIRLean.Fuzz.ivCmul_mem
  AIRLean.Fuzz.ivSub_mem
  AIRLean.Fuzz.ivInv_mem
  AIRLean.Fuzz.ivDiv_mem
  AIRLean.Fuzz.asinCheck_sound
  AIRLean.Fuzz.acosCheck_sound
  AIRLean.Fuzz.atanCheck_sound
  AIRLean.Fuzz.asinhCheck_sound
  AIRLean.Fuzz.acoshCheck_sound
  AIRLean.Fuzz.atanhCheck_sound
  AIRLean.Fuzz.roundEven_near
  AIRLean.Prove.Opq.eval_lt
  AIRLean.Prove.Opq.evalA_lt
  AIRLean.Prove.u64_opq_eq
  AIRLean.Prove.IntObl.clampBits_eq
  AIRLean.Prove.IntObl.call_fltIntr1
  AIRLean.Prove.IntObl.call_fltIntr2
  AIRLean.Prove.IntObl.call_fltIntr3
  AIRLean.Prove.IntObl.call_convert_ff
  AIRLean.Prove.IntObl.call_convert_if
  AIRLean.Prove.IntObl.call_convert_fi
  AIRLean.Prove.IntObl.call_convert_ii
  AIRLean.Prove.IntObl.call_median3
  AIRLean.Prove.IntObl.call_rotate
  AIRLean.Prove.IntObl.call_llvm_abs
  AIRLean.Prove.IntObl.call_sat_arith
  AIRLean.Prove.IntObl.call_hadd
  AIRLean.Prove.IntObl.call_mul_hi
  AIRLean.Prove.IntObl.call_mad_hi
  AIRLean.Prove.IntObl.call_norm_fc
  AIRLean.Prove.GroupLink.go_lifetime
  AIRLean.Prove.selOf_ok
  AIRLean.Prove.scatterStore_ok
  AIRLean.Prove.ex_scatter
  AIRLean.Prove.cond_fold_ok
  AIRLean.Prove.raceCheck_ok
  AIRLean.Prove.priv_alloc_ok
  AIRLean.Prove.priv_free_fold_ok
  AIRLean.Prove.priv_lifetime_ok
  AIRLean.Prove.ptrAddr_ok
  AIRLean.Prove.pcmp_of_toAddr
  AIRLean.Prove.priv_load_int
  AIRLean.Prove.priv_load_flt
  AIRLean.Prove.priv_store_int
  AIRLean.Prove.priv_store_flt
  AIRLean.Prove.priv_memset_ok
  AIRLean.Prove.priv_memcpy_ok
  AIRLean.Prove.priv_loadBytes_ok
  AIRLean.Prove.priv_storeBytes_ok
  AIRLean.Prove.GroupLink.go_mem_zero
  AIRLean.Prove.GroupLink.go_memset
  AIRLean.Prove.GroupLink.go_memcpy_ss
  AIRLean.Prove.GroupLink.go_memcpy_ps
  AIRLean.Prove.GroupLink.go_memcpy_sp
  AIRLean.Prove.exploreSwitch_sim
  AIRLean.Prove.privScatterStore_ok
  AIRLean.Prove.mergePriv_ok
  AIRLean.Prove.mergeStack_ok
  AIRLean.Prove.codecSize_ok
  AIRLean.Prove.decodeBytes_ok_codec
  AIRLean.Prove.encodeBytes_ok_codec
  AIRLean.Prove.symCombine_ok
  AIRLean.Prove.symCombine_sync
  AIRLean.Prove.GroupLink.go_coll_barrier
  AIRLean.Prove.GroupLink.go_coll_simd
  AIRLean.Prove.gatherBytes_ok
  AIRLean.Prove.steps_to_xstar
  AIRLean.Prove.combineTSum_ok
  AIRLean.Prove.groupCollSpec_ok
  AIRLean.Prove.fireCollGroup_ok
  AIRLean.Prove.fireCollGroups_ok
  AIRLean.Prove.runSubRound_sim
  AIRLean.Prove.runEpochLoop_sim
  AIRLean.Prove.crossRaceCheck_disjoint
  AIRLean.Prove.runFp_frame
  AIRLean.Prove.runFp_access_bound
  AIRLean.Prove.order_exec_det
  AIRLean.Prove.grid_det_of_runFp
  AIRLean.Prove.checkGoalArg_holds
  AIRLean.Prove.sliced_goals_hold
  AIRLean.Prove.prove_sound_sliced
  AIRLean.Prove.prove_sound_order_indep
  AIRLean.Prove.prove_sound_grid
  AIRLean.Prove.proveOKSym_of_parts
  AIRLean.Prove.proveOKSliced_of_parts
  AIRLean.IR.WF.wfCFG_terminators_sound
  AIRLean.IR.WF.isWF_sound
  AIRLean.Fuzz.evalDagNodeRaw_alg_mem
  AIRLean.Verdict.Observed.fused_dag_confirmed
  AIRLean.Check.Race.judgeScoped_confirmed
  AIRLean.Check.Relaxed.scopedHb_le_overHb
  AIRLean.Check.Relaxed.overHb_same_tg
  AIRLean.Check.Relaxed.scopedHb_same_tg
  AIRLean.Check.Relaxed.judgeScoped_relaxed
  AIRLean.Check.Replay.judgeRaceScoped_confirmed
  AIRLean.Check.Replay.judgeRaceScoped_refuted
  AIRLean.Prove.FloatBV.fneg_val
  AIRLean.Prove.FloatBV.fabs_val
  AIRLean.Prove.FloatBV.fcmp_val
  AIRLean.Prove.FloatBV.fminmax_val
  AIRLean.Prove.FloatBV.fsat_val
  AIRLean.Prove.FloatBV.opq_val
  AIRLean.Prove.exploreUntil_sim
  AIRLean.Prove.exploreUntil_noJoin
  AIRLean.Sem.SpecUlp.isFiniteBits_ofOrdKey
  AIRLean.Sem.SpecUlp.decodeRat_ordKey_mono
  AIRLean.Sem.SpecUlp.encloseRat_sound
  AIRLean.Sem.SpecUlp.encloseRat_mem_rat
  AIRLean.Nan.birthExt_core_agrees
  AIRLean.Nan.birthExt_core_none_iff
  AIRLean.Nan.birthExt_impossible
  AIRLean.Nan.birthExt_convert_int_impossible
  AIRLean.Nan.birthExt_cause
  AIRLean.Nan.birthExt_domain_cause
  AIRLean.Nan.ShadowRun.unstableBranchLane_exact_false
  AIRLean.Nan.ShadowRun.nearOvf_iff
  AIRLean.Bounds.rmsG_sound
  AIRLean.Bounds.rmsBound_sound
  AIRLean.Bounds.lnG_sound
  AIRLean.Bounds.lnBound_sound
  AIRLean.Bounds.sdpaDs_sound
  AIRLean.Bounds.sdpa_weight_rel
  AIRLean.Bounds.sdpaChain_sound
  AIRLean.Bounds.sdpaBound_sound
  AIRLean.Prove.GroupLink.go_matLoad
  AIRLean.Prove.GroupLink.go_matStore
  AIRLean.Prove.gatherReads_ok
  AIRLean.Prove.fp_addM_ok
  AIRLean.Prove.symMmaAll_ok
  AIRLean.Prove.ex_matLoad
  AIRLean.Prove.ex_matStore
  AIRLean.Prove.proveEquiv_sound
  AIRLean.Prove.proveEquiv_sound_sliced
  AIRLean.Rec.missingSeqRuns_valid
  AIRLean.Sem.RaceDet.vcCovers_empty
  AIRLean.Sem.RaceDet.vcCovers_singleton_iff
  AIRLean.Sem.RaceDet.vcCovers_singleton_self
  AIRLean.Sem.RaceDet.WordSlot.size_eq_toArray
  AIRLean.Sem.RaceDet.WordSlot.toArray_push
  AIRLean.Sem.RaceDet.WordSlot.any_eq_toArray
  AIRLean.Sem.RaceDet.WordSlot.foldl_eq_toArray
  AIRLean.KnownBits.sound_top
  AIRLean.KnownBits.sound_const
  AIRLean.KnownBits.sound_not
  AIRLean.KnownBits.sound_and
  AIRLean.KnownBits.sound_or
  AIRLean.KnownBits.sound_xor
  AIRLean.KnownBits.sound_shl
  AIRLean.KnownBits.sound_lshr
  AIRLean.KnownBits.sound_add
  AIRLean.KnownBits.sound_zext
  AIRLean.KnownBits.sound_trunc
  AIRLean.KnownBits.sound_join_left
  AIRLean.KnownBits.sound_join_right
  AIRLean.KnownBits.sound_uMin
  AIRLean.KnownBits.sound_uMax
  AIRLean.KnownBits.sound_isConst
  AIRLean.KnownBits.sound_ofRange
  AIRLean.Symb.Prog.knownBits_sound
  AIRLean.Symb.Prog.holds_of_knownBits
  AIRLean.Hazard.Ivs.wf_empty
  AIRLean.Hazard.Ivs.wf_singleton
  AIRLean.Hazard.Ivs.contains_iff
  AIRLean.Hazard.Ivs.wf_insert
  AIRLean.Hazard.Ivs.mem_insert_iff
  AIRLean.Hazard.Ivs.wf_subtract
  AIRLean.Hazard.Ivs.mem_subtract_iff
  AIRLean.Hazard.Ivs.wf_union
  AIRLean.Hazard.Ivs.mem_union_iff
  AIRLean.Hazard.Ivs.overlaps_iff
  AIRLean.Hazard.Ivs.wf_inter
  AIRLean.Hazard.Ivs.mem_inter_iff
  AIRLean.Hazard.Ivs.wf_ofRuns
  AIRLean.Sem.TensorProof.contiguousStrides_positive
  AIRLean.Sem.TensorProof.elemOff_lt_span
  AIRLean.Sem.TensorProof.elemOff_injective
  AIRLean.Sem.TensorProof.elemOff_contiguous_injective
  AIRLean.Sem.TensorProof.bitOff_injective
  AIRLean.Sem.TensorProof.frag_injective
  AIRLean.Sem.TensorProof.frag_bounds
  AIRLean.Sem.TensorProof.index_injective
  AIRLean.Sem.TensorProof.coopCoord_injective
  AIRLean.Sem.TensorProof.fragNax_injective
  AIRLean.Sem.TensorProof.fragNax_bounds
  AIRLean.Sem.TensorProof.coopCoordNax_injective
  AIRLean.Sem.TensorProof.slice_positiveStrided
  AIRLean.Sem.TensorProof.slice_inBounds_parent
  AIRLean.Sem.TensorProof.elemOff_addCoord
  AIRLean.Sem.TensorProof.slice_backingElemOff_eq
  AIRLean.Sem.TensorProof.slice_elemOff_lt_parent_span
  AIRLean.Sem.TensorProof.slice_elemOff_injective
  AIRLean.Sem.TensorProof.slice_compose_inBounds
  AIRLean.Sem.TensorProof.slice_compose_baseOff
  AIRLean.Sem.TensorProof.elemByteOff_byteSized
  AIRLean.Sem.TensorProof.elemPtrAddr_bounds
  AIRLean.Sem.TensorProof.elemPtrAddr_aligned_injective
  AIRLean.Sem.TensorProof.elemPtrAddr_injective
  AIRLean.Sem.TensorProof.slice_elemPtrAddr_eq
  AIRLean.Sem.TensorProof.slice_elemPtrAddr_bounds
  AIRLean.Sem.TensorProof.slice_oob_witness
  AIRLean.Sem.MathTab.ops_noExp2_untabled
  AIRLean.Sem.Render.approxBuiltin_not_exact
  AIRLean.Check.SyncRace.syncHb_le_overHb
  AIRLean.Check.SyncRace.checkCutB_sound
  AIRLean.Check.SyncRace.judgeSync_confirmed
  AIRLean.Check.SyncRace.judgeSync_sound
  AIRLean.Check.Replay.judgeRaceSync_confirmed
  AIRLean.Check.Replay.judgeRaceSync_refuted
  AIRLean.Sem.RaceDetSound.vcCovers_join_iff
  AIRLean.Sem.RaceDetSound.vcCovers_mono
  AIRLean.Sem.RaceDetSound.hbLevel_mono
  AIRLean.Sem.RaceDetSound.syncFence_hb_mono
  AIRLean.Sem.RaceDetSound.syncFence_local_no_cross_tg
  AIRLean.Sem.RaceDetSound.syncAtomic_hb_mono
  AIRLean.Sem.RaceDetSound.barrier_hb_mono
  AIRLean.Sem.RaceDetSound.sameValue_iff
  AIRLean.Sem.RaceDetSound.byte_mergeSnap
  AIRLean.Sem.RaceDetSound.recMerge_eq_recNew
  AIRLean.Sem.RaceDetSound.flushWW_agree_implies_flushOK
  AIRLean.Sem.RaceDetSound.flushWW_benign_sound
  AIRLean.Sem.RaceDetSound.pairwise_sameValue_sound
  AIRLean.Sem.RaceDetSound.info_benign_not_full
  AIRLean.Sem.RaceDetSound.info_benign_same_not_aread
  AIRLean.Sem.RaceDetSound.conflict_benign_not_definite
  AIRLean.Sem.RaceDetSound.conflict_definite_sound
  AIRLean.Sem.RaceDetSound.recStep_detects_conflict
  AIRLean.Sem.MemShadowOverlaySound.ovScan_spec
  AIRLean.Sem.MemShadowOverlaySound.ovSetRange_spec
  AIRLean.Sem.MemShadowOverlaySound.size_ovFlatten
  AIRLean.Sem.MemShadowOverlaySound.byteAt_ovFlatten
  AIRLean.Sem.MemShadowOverlaySound.memSh_flatten_flat
  AIRLean.Sem.MemShadowOverlaySound.memSh_ov_byte_eq_flatten
  AIRLean.Sem.MemShadowOverlaySound.memSh_ov_load_eq_flat
  AIRLean.Sem.MemShadowOverlaySound.memSh_ov_exactIn_eq_flat
  AIRLean.Sem.MemShadowOverlaySound.memSh_ov_leafFast_eq_flat
  AIRLean.Sem.MemShadowOverlaySound.memSh_ov_loadSh_eq_flat
  AIRLean.Sem.MemShadowOverlaySound.memSh_ov_setRange
  AIRLean.Sem.MemShadowOverlaySound.memSh_ov_store_byte
  AIRLean.Sem.MemShadowOverlaySound.memSh_ov_load_bitsExact
  AIRLean.Sem.MemShadowOverlaySound.memSh_ov_exactIn_iff
  AIRLean.Sem.MemShadowOverlaySound.memSh_ov_taint_inexact
  AIRLean.Sem.MemShadowOverlaySound.memSh_ov_store_load_bitsExact
  AIRLean.Sem.MemShadowOverlaySound.memSh_ov_leafFast_eq_load
  AIRLean.Sem.MemShadowOverlaySound.memSh_ov_loadSh_bitsExact
  AIRLean.Sem.MemShadowOverlaySound.materializeOverlay_spec
  AIRLean.Sem.MemShadowOverlaySound.hzRec_log_spec
  AIRLean.Sem.MemShadowOverlaySound.hzRec_log_replay_equiv
  AIRLean.Sem.MemShadowOverlaySound.replayHzLog_valid_mono
  AIRLean.Sem.MemShadowOverlaySound.replayHzLog_sets
  AIRLean.Sem.MemShadowOverlaySound.replayHzLog_exact_bit
  AIRLean.Sem.MemShadowOverlaySound.access_hzLog
  AIRLean.Symb.TabSound.sx_eq_toInt
  AIRLean.Symb.TabSound.toW_eq_ofInt
  AIRLean.Symb.TabSound.apply_eq_nodeSem
  AIRLean.Symb.TabSound.tab_mk_sound
  AIRLean.Symb.TabSound.tab_value_eq_evalTm
  AIRLean.Symb.TabSound.tabQuery_wf
  AIRLean.Symb.TabSound.tabQuery_ins_spec
  AIRLean.Symb.TabSound.tabQuery_eval_iff
  AIRLean.Symb.TabSound.tabQuery_unsat_of_check_opt
  AIRLean.Symb.TabSound.tabQuery_unsat_of_opt_imm
  AIRLean.Symb.TabSound.tabQuery_implies_of_check_opt
  AIRLean.Symb.TabSound.tabQuery_invalid_model_sound
  AIRLean.Symb.TabSound.tabQuery_undef_use_sound
  AIRLean.Symb.TabSound.sval_icmpC_eq_intSpec
  AIRLean.Symb.TabSound.sval_conc_eq_bitvec
  AIRLean.Symb.TabSound.amem_cut_cells_spec
  AIRLean.Symb.TabSound.amem_cut_fills_spec
  AIRLean.Symb.TabSound.insPath_sound
  AIRLean.Symb.TabSound.extractVal_sound
  AIRLean.Symb.TabSound.vec_extract_insert_sound
  AIRLean.Sem.FastGep.ops_gep
  AIRLean.Sem.FastGep.gep_eq
  AIRLean.Symb.Poly.eval_norm
  AIRLean.Barriers.same_sites_no_report
  AIRLean.Verdict.violation_unknown_source
  AIRLean.Symb.TabSound.coneTotal_ok
  AIRLean.Symb.TabSound.coneOKB_iff
  AIRLean.Symb.TabSound.tabQuery_unsat_of_coneOKB
  AIRLean.Symb.TabSound.tabQuery_implies_of_coneOKB
  AIRLean.Symb.TabSound.tab_not_rule_sound
  AIRLean.Symb.TabSound.tab_zext_rule_sound
  AIRLean.Symb.TabSound.tab_bin_mk_sound
  AIRLean.Symb.TabSound.tab_narrow_op_sound
  AIRLean.Sem.FinderBridgeSound.byteTainted_load_inexact
  AIRLean.Sem.FinderBridgeSound.taintRange_cover
  AIRLean.Sem.FinderBridgeSound.taintWhole_cover
  AIRLean.Sem.FinderBridgeSound.taintEverything_cover
  AIRLean.Sem.FinderBridgeSound.taintRoots_cover
  AIRLean.Sem.FinderBridgeSound.taintDescs_cover
  AIRLean.Sem.FinderBridgeSound.regionWrites_covers_targets
  AIRLean.Sem.FinderBridgeSound.regionWrites_covers_store
  AIRLean.Sem.FinderBridgeSound.regionWrites_covers_defined_call
  AIRLean.Sem.FinderBridgeSound.mstep_findings_prefix
  AIRLean.Sem.FinderBridgeSound.mrun_sim_eval
  AIRLean.Sem.FinderBridgeSound.mrun_findings_sound
  AIRLean.Sem.GroupModelBridge.runP_of_run
  AIRLean.Sem.GroupModelBridge.tablePhaseExcl_of_tableExcl
  AIRLean.Sem.GroupModelBridge.phaseRaceFree_of_phaseTable
  AIRLean.Sem.GroupModelBridge.loopP_eq_loop
  AIRLean.Sem.GroupModelBridge.loopP_runP
  AIRLean.Sem.GroupModelBridge.loopP_unique_sg
  AIRLean.Sem.GroupModelBridge.loopP_sched_indep_sg
  AIRLean.Sem.GroupModelBridge.tg_det_sg
  AIRLean.Sem.GroupModelBridge.grid_phased_det_sg
  AIRLean.Sem.GroupModelBridge.sched_tg_det
  AIRLean.Sem.GroupModelBridge.sched_tg_det_sg
  AIRLean.Sem.GroupModelBridge.sched_grid_det
  AIRLean.Sem.GroupModelBridge.sched_grid_det_sg
  AIRLean.Sem.GroupModelBridge.sched_runGrid_seqRun
  AIRLean.Sem.GroupModelBridge.sched_runGrid_det
  AIRLean.Prove.epoch_step_bound
  AIRLean.Prove.run_step_bound
  AIRLean.Prove.epoch_progress
  AIRLean.Prove.run_progress
  AIRLean.Prove.run_terminates_all
  AIRLean.Prove.prove_sound_terminates_seq
  AIRLean.Prove.prove_sound_terminates_order
  AIRLean.Prove.prove_sound_terminates_grid
  AIRLean.IR.ParseProof.skipWhile_bounds
  AIRLean.IR.ParseProof.skipWhile_all_true
  AIRLean.IR.ParseProof.skipWhile_stop
  AIRLean.IR.ParseProof.findQuote_bounds
  AIRLean.IR.ParseProof.findQuote_first
  AIRLean.IR.ParseProof.tokEnd_bounds
  AIRLean.IR.ParseProof.tokenize_fuel_sufficient
  AIRLean.IR.ParseProof.tokenize_empty
  AIRLean.IR.ParseProof.tokenize_whitespace
  AIRLean.IR.ParseProof.tokenize_comment
  AIRLean.IR.ParseProof.tokenize_size_le
  AIRLean.IR.ParseProof.skipWhile_congr
  AIRLean.IR.ParseProof.findQuote_congr
  AIRLean.IR.ParseProof.fkind_roundtrip
  AIRLean.IR.ParseProof.binop_roundtrip
  AIRLean.IR.ParseProof.castop_roundtrip
  AIRLean.IR.ParseProof.icmp_roundtrip
  AIRLean.IR.ParseProof.fcmp_roundtrip
  AIRLean.IR.ParseProof.rmw_roundtrip
  AIRLean.IR.ParseProof.ordering_roundtrip
  AIRLean.IR.ParseProof.parseTy_runText_fkind
  AIRLean.IR.ParseProof.parseTy_runText_prim
  AIRLean.IR.ParseProof.parseTy_tokens_roundtrip
  AIRLean.IR.ParseProof.parseValue_undef_roundtrip
  AIRLean.IR.ParseProof.parseValue_poison_roundtrip
  AIRLean.IR.ParseProof.parseValue_zero_roundtrip
  AIRLean.IR.ParseProof.parseValue_null_roundtrip
  AIRLean.IR.ParseProof.parseValue_int_roundtrip
  AIRLean.IR.ParseProof.parseValue_float_hex_roundtrip
  AIRLean.IR.ParseProof.parseValue_local_tok_roundtrip
  AIRLean.IR.ParseProof.parseValue_global_tok_roundtrip
  AIRLean.IR.ParseProof.parseInstrCore_term_roundtrip
  AIRLean.IR.ParseProof.parseInstrCore_cast_roundtrip
  AIRLean.IR.ParseProof.parseInstrCore_icmp_roundtrip
  AIRLean.IR.ParseProof.parseInstrCore_freeze_roundtrip
  AIRLean.IR.ParseProof.parse_isTerminator_eq_wf
  AIRLean.IR.ParseProof.body_blocks_terminated
  AIRLean.IR.ParseProof.fnHeader_blocks_empty
  AIRLean.IR.ParseProof.parseFn_blocks_terminated
  AIRLean.IR.ParseProof.callInstr_op_is_call
  AIRLean.IR.ParseProof.parseInstr_void_no_res
  AIRLean.IR.ParseProof.omap_empty_wf
  AIRLean.IR.ParseProof.omap_insert_wf
  AIRLean.IR.ParseProof.omap_insert_all
  AIRLean.IR.ParseProof.parseModule_valid_utf8
  AIRLean.IR.ParseProof.scan_invariants
  AIRLean.IR.ParseProof.parseModule_blocks_terminated
  AIRLean.IR.ParseProof.parseModule_fn_names_nodup
  AIRLean.IR.ParseProof.parseModule_globals_nodup
  AIRLean.IR.ParseProof.parseModule_types_disjoint_opaque
  AIRLean.Rec.ReaderProof.walkPath_no_parent_never_escapes
  AIRLean.Rec.ReaderProof.safeRelPathPure_nonempty
  AIRLean.Rec.ReaderProof.safeRelPathPure_relative
  AIRLean.Rec.ReaderProof.safeRelPathPure_no_parent_traversal
  AIRLean.Rec.ReaderProof.safeRelPathPure_no_control
  AIRLean.Rec.ReaderProof.safeRelPathPure_confined
  AIRLean.Rec.ReaderProof.blobHeaderOk_sound
  AIRLean.Rec.ReaderProof.checkBlobRec_sound
  AIRLean.Rec.ReaderProof.chunkIds_size
  AIRLean.Rec.ReaderProof.manifestCountOk_sound
  AIRLean.Rec.ReaderProof.decompressLz4Raw_zero
  AIRLean.Rec.ReaderProof.shuffle4_size
  AIRLean.Rec.ReaderProof.unshuffle4_size
  AIRLean.Rec.ReaderProof.src_sub_size
  AIRLean.Rec.ReaderProof.overlay_isSome_iff_copyCovers
  AIRLean.Rec.ReaderProof.overlay_rejects_before_start
  AIRLean.Rec.ReaderProof.overlay_rejects_right_edge
  AIRLean.Rec.ReaderProof.overlay_bounds
  AIRLean.Rec.ReaderProof.applyGpuBindings_size
  AIRLean.Rec.ReaderProof.applyGpuBindings_unmarked
  AIRLean.Rec.ReaderProof.applyGpuBindings_preserves_identity
  AIRLean.Rec.ReaderProof.checkOverflowPureWithSeal_rejects_unrecorded
  AIRLean.Rec.ReaderProof.checkOverflowPureWithSeal_sound
  AIRLean.Rec.ReaderProof.checkFuzzWithSeal_never_definite
  AIRLean.Rec.ReaderProof.checkObservedWithSeal_observed_never_definite
  AIRLean.Rec.ReaderProof.checkObservedWithSeal_guard_no_seal
  AIRLean.Rec.ReaderProof.checkHazardWithSeal_gpuError_never_definite
  AIRLean.Rec.ReaderProof.checkApiPureWithSeal_sound
  AIRLean.Rec.ReaderProof.launchLimitFalse_none_sound
  AIRLean.Sem.RaceDetSound.atomicExempt_false_of_mixed_size
  AIRLean.Sem.RaceDetSound.atomicExempt_false_of_narrow_scope_cross_tg
  AIRLean.Sem.RaceDetSound.atomicExempt_false_of_thread_scope
  AIRLean.Sem.RaceDetSound.recStep_detects_non_exempt_atomic
  AIRLean.Check.Race.atomicPairExempt_false_of_mixed_size
  AIRLean.Check.Race.atomicPairExempt_false_of_narrow_scope_cross_tg
  AIRLean.Check.Race.atomicPairExempt_false_of_thread_scope
  AIRLean.Check.SyncRace.atomicSyncExempt_iff
  AIRLean.CmdOrder.dualRank_not_plus
  AIRLean.CmdOrder.dualRank_not_ge_plus
  AIRLean.CmdOrder.graph_dualRank_ok
  AIRLean.Verdict.Assumptions.registry_nonempty
  AIRLean.Verdict.Assumptions.registry_ids_nodup
  AIRLean.Verdict.Assumptions.isKnown_iff_mem
  AIRLean.Verdict.Trust.ruleAssumptions_known
  AIRLean.Verdict.Trust.forFinding_assumptions_known
  AIRLean.Verdict.Trust.forFinding_assumptionStates_ids
  AIRLean.KnownBits.sound_sub
  AIRLean.KnownBits.sound_mulPow2
  AIRLean.KnownBits.sound_sext
  AIRLean.KnownBits.sound_extract
  AIRLean.KnownBits.sound_concat
  AIRLean.KnownBits.sound_concatW
  AIRLean.KnownBits.disjoint_or_eq_add
  AIRLean.KnownBits.and_redundant_right
  AIRLean.KnownBits.and_mask_eq_self
  AIRLean.Symb.SState.kbRule_ok
  AIRLean.Prove.Opq.eval_commAB
  AIRLean.Prove.Opq.evalA_commAB
  AIRLean.Prove.Rewrite.or_shl_zext_concat
  AIRLean.Prove.Rewrite.add_shl_zext_concat
  AIRLean.Prove.Rewrite.extract_shl_zext_bf16
  AIRLean.Prove.Rewrite.and_shl_mask
  AIRLean.Prove.PackedDecode.evalTable_sound
  AIRLean.Prove.PackedDecode.tablesEq_sound
  AIRLean.Prove.PackedDecode.tablesEq4_sound
  AIRLean.Prove.PackedDecode.tablesEq8_sound
  AIRLean.Prove.PackedDecode.matchesTable_sound
  AIRLean.Prove.FloatBV.fflush_val
  AIRLean.Prove.FloatBV.fclamp_val
  AIRLean.Prove.FloatBV.fmax3_val
  AIRLean.Prove.FloatBV.fmedian3_val
  AIRLean.Prove.FloatBV.fpick_val
  AIRLean.Prove.FloatBV.fstep_val
  AIRLean.Prove.FloatBV.bf16ToF32_val
  AIRLean.Prove.FloatBV.f32ToBf16_val
  AIRLean.Prove.equivPairs_mem
  AIRLean.Prove.UnitLifting.intervalsDisjointB_sound
  AIRLean.Prove.UnitLifting.unitDisjointB_sound
  AIRLean.Prove.UnitLifting.unitDisjoint_implies_gridIndep
  AIRLean.Prove.UnitLifting.unitDisjoint_implies_gridDet_of_runFp
  AIRLean.Prove.SegmentCensus.boundedPtrDisjointB_sound
  AIRLean.Prove.SegmentCensus.hullDisjointB_sound
  AIRLean.Prove.SegmentCensus.gcdDisjointB_sound
  AIRLean.Prove.SegmentCensus.slotsSeparatedB_sound
  AIRLean.Prove.SegmentCensus.digitsSeparatedB_sound
  AIRLean.Prove.SegmentCensus.censusDisjointB_sound
  AIRLean.Prove.AtomicRedOp.eval_comm
  AIRLean.Prove.AtomicRedOp.eval_assoc
  AIRLean.Prove.AtomicRedOp.eval_ident_left
  AIRLean.Prove.AtomicRedOp.eval_ident_right
  AIRLean.Prove.foldRed_perm
  AIRLean.Prove.AtomicRedOp.dagApply_val
  AIRLean.Prove.evalReducedCell_val
  AIRLean.Prove.evalReducedCell_perm_eq
  AIRLean.Prove.atomicOK_of_redOp
  AIRLean.Prove.benignWriteObl_same_dag
  AIRLean.Prove.benignWriteObl_iff
  AIRLean.Prove.benignWriteObl_sound
  AIRLean.Prove.benignWrite_final_unique
  AIRLean.Sem.ReplayPrefix.fromJson_toJson
  AIRLean.Sem.ReplayPrefix.replayWithPrefix_clean_det
  AIRLean.Sem.AffineRun.AffineWordRun.expand_size
  AIRLean.Sem.AffineRun.AffineWordRun.expand_extend
  AIRLean.Sem.AffineRun.AffineWordRun.hasConflictWith_iff
  AIRLean.Sem.AffineRun.CompressedWordSlot.expand_pushRec
  AIRLean.Sem.AffineRun.CompressedWordSlot.hasConflictWith_iff
  AIRLean.Sem.AffineRun.AffineTraceRun.expand_size
  AIRLean.Sem.AffineRun.expandTrace_pushEvent
  AIRLean.Sem.AffineRun.expandTrace_compressTrace
  AIRLean.Prove.TensorBridge.resolveCoopCoord_nax_unverified_err
  AIRLean.Prove.TensorBridge.resolveCoopCoord_apple9_injective
  AIRLean.Prove.TensorBridge.resolveCoopCoord_nax_injective
  AIRLean.Prove.TensorBridge.scaleReplicaObls_same_dag
  AIRLean.Prove.TensorBridge.scaleReplicaObls_sound
  AIRLean.Prove.TensorBridge.tileLayout_elemOff_lt_span
  AIRLean.Prove.IntRedOp.eval_comm
  AIRLean.Prove.IntRedOp.eval_assoc
  AIRLean.Prove.IntRedOp.eval_ident_left
  AIRLean.Prove.IntRedOp.eval_ident_right
  AIRLean.Prove.foldBV_append
  AIRLean.Prove.foldBV_perm
  AIRLean.Prove.foldBV_chunks
  AIRLean.Prove.evalIntFold_val
  AIRLean.Prove.evalIntFold_split_eq
  AIRLean.Prove.evalIntFold_perm_eq
  AIRLean.Prove.evalIntFold_chunks_eq
  AIRLean.Prove.OutputFamily.disjoint_sound
  AIRLean.Prove.RealPoly.eval_ofExpr
  AIRLean.Prove.idealRealEquivB_sound
  AIRLean.Prove.idealReal_never_bitExact
  AIRLean.Prove.RedundantBarrier.pairDisjointB_sound
  AIRLean.Prove.RedundantBarrier.barrierRedundantB_sound
  AIRLean.Prove.RedundantBarrier.barrierRedundant_preserves_epoch_raceFree
  AIRLean.Prove.RedundantBarrier.barrierRedundant_preserves_epoch_final_unique
  AIRLean.Prove.RedundantBarrier.barrierRedundant_preserves_phases_raceFree
  AIRLean.Verdict.StopReasons.StopReason.code_injective
  AIRLean.Verdict.StopReasons.StopReason.ok_not_resourceLimit
  AIRLean.Verdict.StopReasons.CheckStatus.toString_injective
  AIRLean.Check.SyncRace.releaseSeq_le_overReleaseSeq
  AIRLean.ApiRules.how_ofString_aliasable
  AIRLean.ApiRules.how_isDestroy_aliasable
  AIRLean.ApiRules.aliasable_standalone_not_definite
  AIRLean.ApiRules.aliasable_definite_requires_exact_overlap
  AIRLean.ApiRules.aliasable_completed_none
  AIRLean.Overflow.shrunkConst_rep_mod
  AIRLean.Overflow.shrunkFits_sound_mod
  AIRLean.Overflow.shrunkFitsU_sound_mod
  AIRLean.Overflow.shrunkFits_zero
  AIRLean.Overflow.shrunkFitsU_zero
  AIRLean.Overflow.zextFits_sound_mod
  AIRLean.Overflow.zextFits_zero
  AIRLean.Overflow.shiftOf_sound
  AIRLean.Overflow.accumRun_abs_le
  AIRLean.Overflow.accumSafeSigned32B_sound
  AIRLean.Overflow.accumExceedsSigned32B_witness
  AIRLean.Overflow.accumSafe_disjoint_exceeds
  AIRLean.Overflow.IntAccumSpec.ofKind_wf
  AIRLean.Overflow.i8MulI8_extremal_achievable
  AIRLean.Overflow.i16MulI16_extremal_achievable
  AIRLean.Overflow.classifyAccum_safe_sound
  AIRLean.Overflow.classifyAccum_suspect_exceeds
  AIRLean.Overflow.definiteWrap_downgrades_on_guard
  AIRLean.Overflow.runGuarded_findings_eq
  AIRLean.Overflow.definiteWrap_guarded_sound
  AIRLean.Verdict.StageD.filterMixedNan_drops_aligned_nan
  AIRLean.Verdict.StageD.mcTolerance_rejects_spurious_inf
  AIRLean.Verdict.StageD.mcTolerance_rejects_inf_sign_mismatch
  AIRLean.Verdict.StageD.mcJudge_rejects_spurious_inf
  AIRLean.FormatBounds.truncBlock_of_terms
  AIRLean.FormatBounds.truncBlockChain_bound
  AIRLean.FormatBounds.truncBlockDotB_sound
  AIRLean.FormatBounds.truncBlockDotB_nonneg
  AIRLean.Fuzz.truncBlockDotB_ge_dotB
  AIRLean.Fuzz.truncBlockDotB_sound
  AIRLean.Fuzz.elemLibBound_nonneg
  AIRLean.Fuzz.elemLibBound_exp_ge_base
  AIRLean.Fuzz.elemLibBound_gelu_ge_mag
  AIRLean.Fuzz.elemLibBound_mono_z
  AIRLean.Check.Replay.aliasPtr_view
  AIRLean.Check.Replay.aliasLoc_neg_off
  AIRLean.Check.Replay.aliasPtr_neg_off_oob
  AIRLean.Check.Replay.heapAlias_shared_byte
  AIRLean.Check.Replay.memcpyStrictOps_memmove
  AIRLean.Check.Replay.memcpyStrictOps_overlap_err
  AIRLean.Sem.Concrete.memcpyChecked_overlap_err
  AIRLean.Sem.Concrete.memcpyChecked_disjoint
  AIRLean.Sem.GroupEval.memcpyLocOverlap_disjoint
  AIRLean.Sem.GroupEval.checkMemcpyOverlap_memmove_ok
  AIRLean.Sem.GroupEval.checkMemcpyOverlap_zero_ok
  AIRLean.Sem.FinderSoundFnext.memcpyOverlapFnd_fndOK
  AIRLean.Sem.TensorProof.sliceBase_preserves_alloc_window
  AIRLean.Sem.TensorProof.sliceBaseOk_rejects_wrap
  AIRLean.Sem.TensorProof.sliceBaseOk_rejects_slot_escape
  AIRLean.Sem.TensorProof.sliceBaseOk_in_window
  AIRLean.Verdict.Assumptions.registry_count
  AIRLean.Verdict.Trust.citedTheorems_nodup
  AIRLean.Verdict.Trust.defaultTriggerState_unknown_unregistered
  AIRLean.Verdict.Trust.refineTriggerStates_ids
  AIRLean.Verdict.Trust.refineOne_atomicsFree_notApplicable
  AIRLean.Verdict.Trust.refineOne_preserves_triggered
  AIRLean.Verdict.Trust.refineTriggerStates_preserves_triggered
  AIRLean.Verdict.Trust.forFinding_theorems_in_cited
  AIRLean.Verdict.Trust.forFinding_symb_sizes_has_host_contract
  AIRLean.Verdict.Trust.forFinding_sem_has_replay
  AIRLean.Verdict.ProfileMonotone.ProfileLe.refl
  AIRLean.Verdict.ProfileMonotone.ProfileLe.trans
  AIRLean.Verdict.ProfileMonotone.profile_supports_monotone
  AIRLean.Verdict.ProfileMonotone.profile_monotone
  AIRLean.Verdict.ProfileMonotone.untested_profile_caps_measured
  AIRLean.Verdict.ProfileMonotone.untested_le_any_profile
  AIRLean.Verdict.ProfileMonotone.empty_profile_rejects_measured
  AIRLean.Verdict.ProfileMonotone.empty_profile_caps_measured
  AIRLean.Verdict.ProfileMonotone.testedProfiles_wellFormed
  AIRLean.Verdict.ProfileMonotone.verified_nax_layout_implies_tensorNax
  AIRLean.Rec.Cert.metallibBitcodeRequiredOk_v2_missing
  AIRLean.Verdict.Seal.record_mismatch_nonce_rejected
  AIRLean.Verdict.Seal.record_mismatch_dispatchKey_rejected
  AIRLean.Prove.proveEquiv_sound_terminates
  AIRLean.Prove.proveEquiv_sound_sliced_terminates
  AIRLean.Prove.TensorBridge.symMatmul2dTileChecked_nax_half_err
  AIRLean.Prove.TensorBridge.symMatmul2dTileChecked_nax_bf16_f32_err
  AIRLean.Prove.TensorBridge.symMatmul2dTileChecked_packed_err
  AIRLean.Prove.TensorBridge.symMatmul2dTileChecked_err_of_not_exact
  AIRLean.Prove.TensorBridge.symMatmul2dTileChecked_exact_ok
  AIRLean.Prove.TensorBridge.symMatmul2dTileCoopChecked_nax_unverified_err
  AIRLean.Prove.TensorBridge.symMatmul2dTileCoopChecked_exact_ok
  AIRLean.Prove.SweepDisjoint.sortSpans_sorted
  AIRLean.Prove.SweepDisjoint.mem_sortSpans_iff
  AIRLean.Prove.SweepDisjoint.scanSortedSpans_sound
  AIRLean.Prove.SweepDisjoint.allDisjointSweep_sound
  AIRLean.Prove.SweepDisjoint.allDisjointSweep_sound_idx
  AIRLean.Prove.RealBridge.realBridge_tier_ne_bitExact
  AIRLean.Prove.RealBridge.ExpPoly.eval_ofExpr
  AIRLean.Prove.RealBridge.expPolyEquivB_sound
  AIRLean.Prove.RealBridge.onlineSoftmax_rescaling_sound
  AIRLean.Prove.RealBridge.AtomTable.intern_same
  AIRLean.Prove.RealBridge.schwartzZippelRefuteB_sound
  AIRLean.Prove.RealBridge.schwartzZippelRefuteB_implies_not_equiv
  AIRLean.Prove.RealBridge.schwartzZippelRefuteExpB_sound
  AIRLean.Prove.RealBridge.schwartzZippelRefuteExpB_implies_not_equiv
  AIRLean.Prove.Dy.add_toRat
  AIRLean.Prove.Dy.sub_toRat
  AIRLean.Prove.Dy.mul_toRat
  AIRLean.Prove.Dy.leB_sound
  AIRLean.Prove.Dy.shiftRightRoundUp_sound
  AIRLean.Prove.DyEst.const_sound
  AIRLean.Prove.DyEst.var_sound
  AIRLean.Prove.DyEst.neg_sound
  AIRLean.Prove.DyEst.add_sound
  AIRLean.Prove.DyEst.sub_sound
  AIRLean.Prove.DyEst.mul_sound
  AIRLean.Prove.DyEst.fma_sound
  AIRLean.Prove.DyEst.round_sound
  AIRLean.Prove.DyEst.compressErr_sound
  AIRLean.Prove.DyEst.withinTolB_sound
  AIRLean.Prove.boundedError_ne_bitExact
  AIRLean.Prove.boundedError_ne_idealReal
  AIRLean.Prove.boundedError_label_ne_bitExact
  AIRLean.Prove.boundedError_label_ne_idealReal
  AIRLean.Prove.precGateOk_iff_no_findings
  AIRLean.Prove.precGateOk_clean_no_narrow_loop
  AIRLean.Prove.precGateOk_clean_no_narrow_exp
  AIRLean.Prove.no_narrow_fptrunc_implies_precGateOk
  AIRLean.Verdict.PrecisionLint.ofFunction_all_suspect
  AIRLean.Verdict.PrecisionLint.ofFunction_never_definite
  AIRLean.Verdict.PrecisionLint.ofModule_all_suspect
  AIRLean.Verdict.PrecisionLint.ofFunction_empty_iff_precGateOk
  AIRLean.Prove.LoopSummary.runAffineLoop_eq_summary
  AIRLean.Prove.LoopSummary.summarizeSteps_append
  AIRLean.Prove.LoopSummary.summarizeSteps_chunks
  AIRLean.Prove.LoopSummary.summarizePow_eq_replicate
  AIRLean.Prove.LoopSummary.ratSemiringLaw
  AIRLean.Prove.LoopSummary.bvSemiringLaw
  AIRLean.Prove.LoopSummary.intSemiringLaw
  AIRLean.Prove.LoopSummary.tropMaxSemiringLaw
  AIRLean.Prove.LoopSummary.pingPong_disjoint_slots
  AIRLean.Prove.LoopSummary.pingPong_steadyStep_comm
  AIRLean.Prove.LoopSummary.pingPong_slotTrace_eq
  AIRLean.Prove.LoopSummary.pingPongUnrolled2_slotTrace_eq
  AIRLean.Prove.LoopSummary.pingPong_parity_equiv
  AIRLean.Prove.LoopSummary.pingPongUnrolled2_parity_equiv
  AIRLean.Prove.FastDivmod.fastDiv_sound
  AIRLean.Prove.FastDivmod.fastRem_sound
  AIRLean.Prove.FastDivmod.fastDivBV32_sound
  AIRLean.Prove.FastDivmod.fastRemBV32_sound
  AIRLean.Prove.FastDivmod.fastDivBV32Add_sound
  AIRLean.Prove.FastDivmod.fastRemBV32Add_sound
  AIRLean.Prove.FastDivmod.fneg_fneg_id
  AIRLean.Prove.FastDivmod.fabs_fabs_id
  AIRLean.Prove.FastDivmod.fabs_fneg_id
  AIRLean.Prove.FastDivmod.pack_unpack_non_nan
  AIRLean.Prove.FastDivmod.bf16_roundtrip_spec_non_nan
  AIRLean.Prove.FastDivmod.bf16_roundtrip_non_nan
  AIRLean.Prove.FastDivmod.bf16_roundtrip_apple_flush
  AIRLean.Prove.FastDivmod.bf16_roundtrip_apple_non_sub
  AIRLean.Prove.FastDivmod.spec_mul_one_non_nan
  AIRLean.Prove.FastDivmod.spec_one_mul_non_nan
  AIRLean.Prove.FastDivmod.spec_div_one_non_nan
  AIRLean.Prove.FastDivmod.mulR_one_non_nan
  AIRLean.Prove.FastDivmod.one_mulR_non_nan
  AIRLean.Prove.FastDivmod.divR_one_non_nan
  AIRLean.Prove.FastDivmod.binop_mul_one_non_nan
  AIRLean.Prove.FastDivmod.binop_div_one_non_nan
  AIRLean.Prove.carrySums_ok
  AIRLean.Prove.runFromFlags_sim
  AIRLean.Prove.runFromFlags_iv_coll
  AIRLean.Prove.runGroupFlags_blocks
  AIRLean.Prove.groupsFromFlags_runs_fp
  AIRLean.Prove.crossRaceCheckSweep_disjoint
  -- Wave 6 soundness & zero-FP theorems
  AIRLean.Check.PoisonBranch.pureCall_no_ptr
  AIRLean.Check.PoisonBranch.step_pure_ext
  AIRLean.Sem.Eval.ibinLane_poison_div_zero
  AIRLean.Sem.Eval.ibinLane_poison_div_zero_wide
  AIRLean.Sem.load_store_ptr_partial_overwrite_err
  AIRLean.Check.Race.sameSimdAtomicConflict_not_racyB
  AIRLean.Check.SyncRace.sameSimdAtomicConflict_not_racySyncB
  AIRLean.Overflow.shrunkIn_two_phi_cycle_none
  AIRLean.Overflow.zextIn_two_phi_cycle_none
  AIRLean.Overflow.resolveRoot_mixed_stays_none
  AIRLean.Overflow.accumRunSub_eq_neg
  AIRLean.Overflow.accumExceedsSigned32B_negateStep_witness
  AIRLean.Nan.ShadowRun.isInfCancel_fsub_neg_inf
  AIRLean.Nan.ShadowRun.isInfCancel_fadd_opp_inf
  AIRLean.Nan.ShadowRun.isFtzZeroDivZero_subnormal_true
  AIRLean.Symb.checkProgFlavor_sound
  AIRLean.Symb.encodeChecked_some_holds
  AIRLean.Symb.Prog.holds_of_checkProofWithFallback_opt
  AIRLean.Symb.Search.isSortedSubset_sound
  AIRLean.Prove.Dy.appleRoundEta_bfloat_eq_ftzTau
  AIRLean.Prove.Dy.maxFinite_lt_rneOverflow
  AIRLean.Prove.DyEst.roundFmtChecked?_sound
  AIRLean.Prove.DyEst.fmaRoundFmtChecked?_sound
  AIRLean.Prove.DyEst.select_stable_sound
  AIRLean.Prove.DyEst.select_unstable_sound
  AIRLean.Prove.DyEst.sterbenzExactB_sound
  AIRLean.Prove.RealBridge.AtomKey.fuelLimit_side_ne
  AIRLean.Prove.RealBridge.latticeEquivB_sound
  AIRLean.Prove.RealBridge.expRatEquivB_sound
  AIRLean.Prove.RealBridge.schwartzZippelRefuteExpDualB_implies_not_equiv
  AIRLean.Prove.writeValMap_unique_of_some
  AIRLean.Prove.writeValMap_conflict_none
  AIRLean.Prove.RedundantBarrier.barrierRedundantForSpaceB_sound
  AIRLean.Prove.equivLayoutOK_implies_aliasLayoutOK
  AIRLean.Prove.privMemcpyDisjoint_no_overlap
  AIRLean.Verdict.assumptionGate_violated_blocks_strong
  AIRLean.Verdict.Seal.allowed_prove
  AIRLean.Verdict.Trust.refineOne_disjointBufs_violated
  AIRLean.Verdict.Trust.violated_blocks_strong_tier
  -- Wave 7 new modules: RoundoffExt & RoundoffBridge
  AIRLean.Prove.DyAffine.add_sound
  AIRLean.Prove.DyAffine.sub_sound
  AIRLean.Prove.DyAffine.sub_self_zero
  AIRLean.Prove.DyAffine.mul_sound
  AIRLean.Prove.DyAffine.toInterval_sound
  AIRLean.Prove.DyEst.inv?_sound
  AIRLean.Prove.DyEst.div?_sound
  AIRLean.Prove.DyEst.sqrt?_sound
  AIRLean.Prove.DyEst.approxUlp_sound
  AIRLean.Prove.DyEst.permInvariantSum_sound
  AIRLean.Prove.DyEst.tighten_sound
  AIRLean.Prove.DyEst.roundDir_sound
  AIRLean.Prove.checkDichotomyB_sound
  AIRLean.Prove.dy_unitRoundoff_eq_half_ulp
  AIRLean.Prove.dy_maxFinite_eq_format
  AIRLean.Prove.roundE_exact_error_bound
  AIRLean.Prove.apple_bfloat_flush_bound
  AIRLean.Prove.apple_bfloat_subnormalEta_insufficient
  AIRLean.Prove.roundBf_exact_error_bound
  AIRLean.Prove.roundE_fz32_exact_error_bound
  -- Wave 7 new modules: DiffBound, WrappedInterval, Congruence, SolverOpts
  AIRLean.Symb.checkChain_sound
  AIRLean.Symb.checkNegCycleB_unsat
  AIRLean.Symb.findNegCycle?_unsat
  AIRLean.Symb.WInt.memB_iff
  AIRLean.Symb.WInt.arcCoversB_sound
  AIRLean.Symb.WInt.mem_add
  AIRLean.Symb.WInt.mem_sub
  AIRLean.Symb.WInt.mem_join_left
  AIRLean.Symb.WInt.mem_join_right
  AIRLean.Symb.WInt.disjointB_sound
  AIRLean.Symb.WInt.mem_meet
  AIRLean.Symb.Congruence.mem_add
  AIRLean.Symb.Congruence.mem_mul
  AIRLean.Symb.Congruence.disjointB_sound
  AIRLean.Symb.IntervalCongruence.reduce_sound
  AIRLean.Symb.IntervalCongruence.reduce_bot_unsat
  AIRLean.Symb.Pow2Abs.mem_mul
  AIRLean.Symb.StrideMod.no_alias_of_disjointB
  AIRLean.Symb.Prog.holds_of_withExtremumFacts
  AIRLean.Symb.Prog.holds_of_check_extremumFacts
  AIRLean.Symb.factorCommonConjuncts_equiv
  AIRLean.Symb.factorCommonAll_equiv
  AIRLean.Symb.lowerLinear_sound
  AIRLean.Symb.lowerLinear_valid_iff
  AIRLean.Symb.lowerLinear_size_linear
  -- Wave 7 new modules: FoldExt, AtomicSlotAxioms, ShiftAlignCheck, FeatureCheck, Corollaries
  AIRLean.Prove.doubleFoldBV_transpose
  AIRLean.Prove.doubleFoldBV_eq_foldBV_flatten
  AIRLean.Prove.transposePow2_involutive
  AIRLean.Prove.transpose4x4_involutive
  AIRLean.Prove.transpose8x8_involutive
  AIRLean.Prove.doubleFoldBV_transposePow2
  AIRLean.Prove.atomicFetchAdd_unique_returns
  AIRLean.Prove.cas_single_winner
  AIRLean.Prove.rclassCompatibleB_sound
  AIRLean.Prove.freeKeyB_sound
  AIRLean.Prove.ORun.contains_iff_mem_expand
  AIRLean.Prove.Offs.contains_iff
  AIRLean.Overflow.shiftCountOobB_iff
  AIRLean.Overflow.knownBits_shiftCount_always_oob
  AIRLean.Overflow.knownBits_shiftCount_always_safe
  AIRLean.Overflow.loopCounterCanWrap32B_witness
  AIRLean.Overflow.loopCounterCanWrap32B_safe
  AIRLean.Overflow.alignOkB_iff
  AIRLean.Overflow.constMutOverlapB_iff
  AIRLean.Overflow.privateScopedAtomicB_iff
  AIRLean.Verdict.FeatureCheck.FeatureIssue.blocks_some_engine
  AIRLean.Verdict.FeatureCheck.disqualifiers_nonempty_iff_restricted
  AIRLean.Verdict.FeatureCheck.disqualifiers_empty_iff_allSupported
  AIRLean.Verdict.FeatureCheck.clean_module_supports_all
  AIRLean.Verdict.Corollaries.confirmed_or_definite_has_authorized_seal
  AIRLean.Verdict.Corollaries.violated_assumption_never_strong
  AIRLean.Verdict.Corollaries.untested_hw_caps_measured_only
  AIRLean.Verdict.Corollaries.proved_kernel_terminates_and_ensures
  AIRLean.Verdict.Corollaries.proved_equiv_terminates_and_agrees
  AIRLean.Verdict.OptGate.decide_accept_implies_safe
  AIRLean.Verdict.OptGate.decide_strict_accept_requires_proved
  AIRLean.Verdict.OptGate.decide_compile_fail_rejects
  AIRLean.Verdict.OptGate.decide_safety_bug_rejects
  AIRLean.Verdict.OptGate.decide_diff_mismatch_rejects
  AIRLean.Verdict.OptGate.decide_equiv_refuted_rejects
  AIRLean.Verdict.OptGate.decide_strict_unproved_never_accepts
  AIRLean.Verdict.OptGate.decide_monotone_strict
  AIRLean.Verdict.OptGate.decide_spec_digest_mismatch_rejects
  AIRLean.Verdict.OptGate.badge_ok_implies_accepted_clean
  AIRLean.Verdict.OptGate.untainted_implies_strict_no_bypass
  AIRLean.Verdict.OptGate.assumptions_all_known
  -- Inverse reciprocal-division recovery & Symb/Simp canonicalization
  AIRLean.Prove.FastDivmod.recoverUnsignedDiv32_sound
  AIRLean.Prove.FastDivmod.recoverUnsignedDiv32Add_sound
  AIRLean.Prove.FastDivmod.fastSDivBV32_sound
  AIRLean.Prove.FastDivmod.recoverSignedDiv32_sound
  AIRLean.Symb.SState.matchRecipDivU32_ok
  -- Relational segment simulation & LoopSummary -> EquivSound wiring
  AIRLean.Prove.RelSim.RelSim.refl
  AIRLean.Prove.RelSim.RelSim.trans
  AIRLean.Prove.RelSim.RelSim.match_finished_run
  AIRLean.Prove.RelSim.RelSim.totalRefine
  AIRLean.Prove.RelSim.RelSim.regionRefines
  AIRLean.Prove.RelSim.Run.splitAtExit
  AIRLean.Prove.RelSim.RegionRefines.totalRefineFunction
  AIRLean.Prove.RelSim.pairedLoop
  AIRLean.Prove.RelSim.pairedLoop_unroll
  AIRLean.Prove.RelSim.pairedLoop_unroll_with_tail
  AIRLean.Prove.RelSim.rebaseMem_disjoint_reads
  AIRLean.Prove.RelSim.rebaseMem_commutes_disjoint
  AIRLean.Prove.RelSim.sweepDisjoint_rebaseMem_comm
  AIRLean.Prove.RelSim.iterBijection_map_equiv
  AIRLean.Prove.RelSim.iterBijection_mapFrame_equiv
  AIRLean.Prove.RelSim.iterBijection_reduce_equiv
  AIRLean.Prove.RelSim.affineLoop_summary_relSim
  AIRLean.Prove.RelSim.affineLoop_summary_regionRefines
  AIRLean.Prove.RelSim.affineLoop_chunks_regionRefines
  AIRLean.Prove.RelSim.pingPong_relSim
  AIRLean.Prove.RelSim.pingPong_regionRefines
  AIRLean.Prove.RelSim.pingPongUnrolled2_regionRefines
  AIRLean.Prove.proveEquiv_sound_regionRefines
  AIRLean.Prove.proveEquiv_sound_sliced_regionRefines
  AIRLean.Prove.equiv_of_regionRefines
  AIRLean.Prove.equiv_of_prefix_loopSummary_continuation
  AIRLean.Prove.equiv_of_prefix_pingPong_continuation
  -- Pure Lean Metallib & LLVM Bitcode bitstream parser
  AIRLean.IR.Metallib.parseHeader_magic_ok
  AIRLean.IR.Metallib.parseMetallib_magic_ok
  AIRLean.IR.Metallib.parseMetallib_magic_bytes
  AIRLean.IR.Metallib.parseMetallib_slices_in_bounds
  AIRLean.IR.Metallib.parseMetallib_bitcode_size_eq
  AIRLean.IR.Metallib.findKernel_mem
  AIRLean.IR.Metallib.parseMetallib_unique_check
  AIRLean.IR.Bitcode.unwrapBitcode_magic_ok
  AIRLean.IR.Bitcode.decodeBitcode_magic_ok
  AIRLean.IR.Bitcode.BitReader.pos_le_end
  AIRLean.IR.Bitcode.BitReader.align32_pos_le_end
  AIRLean.IR.Bitcode.bitReader_vbr_terminates
  AIRLean.IR.Bitcode.parseAbbrev_sound
  -- Pure Lean ReportLint & DiffCheck native CLI core
  AIRLean.Verdict.ReportLint.checkReportGT_ok_implies_valid_assumptions
  AIRLean.Verdict.ReportLint.checkReport_ok_implies_valid_assumptions
  AIRLean.Verdict.ReportLint.verifyOptReceipt_ok_badge_implies_clean
  AIRLean.Verdict.ReportLint.verifyOptReceipt_ok_assumptions_valid
  AIRLean.Verdict.DiffCheck.diff_identical_no_regressions
  AIRLean.Verdict.DiffCheck.decideDiffExit_added_strong_exits_one
  AIRLean.Verdict.DiffCheck.decideDiffExit_escalated_strong_exits_one
  AIRLean.Verdict.DiffCheck.decideDiffExit_coverage_drop_exits_three
  -- Proof-carrying FP error certificates & Arbitrary-N RelSimCheck
  AIRLean.Prove.FpCert.EvalExact.det
  AIRLean.Prove.FpCert.evalEstRounded?_sound
  AIRLean.Prove.FpCert.evalEstExact?_sound
  AIRLean.Prove.FpCert.exactEquivB_sound
  AIRLean.Prove.FpCert.evalAffine?_sound
  AIRLean.Prove.FpCert.boundAlgDiff_sound
  AIRLean.Prove.FpCert.diffEnvelope_sound
  AIRLean.Prove.FpCert.withinRatTolB_sound
  AIRLean.Prove.FpCert.checkSingleBox_sound
  AIRLean.Prove.FpCert.checkBoxSubdiv_sound
  AIRLean.Prove.FpCert.checkFpErrorCert_sound
  AIRLean.Prove.FpCert.fpErrorCert_tier_separation
  AIRLean.Prove.RelSimCheck.chunkList_flatten
  AIRLean.Prove.RelSimCheck.unrolledAffine_equiv_all_n
  AIRLean.Prove.RelSimCheck.affineLoop_chunkList_regionRefines
  AIRLean.Prove.RelSimCheck.spansCommute_of_allDisjointSweep
  AIRLean.Prove.RelSimCheck.checkParamNCert_sound
  -- All-input, all-thread Universal Safety Prover (OOB / DRF / Termination)
  AIRLean.Prove.UniversalSafety.checkAffineBoundsB_sound
  AIRLean.Prove.UniversalSafety.checkAllAffineBoundsB_sound
  AIRLean.Prove.UniversalSafety.checkAffineAlignB_sound
  AIRLean.Prove.UniversalSafety.checkDiffBoundOobB_sound
  AIRLean.Prove.UniversalSafety.checkAffineDrfB_sound
  AIRLean.Prove.UniversalSafety.checkSweepDrfB_sound
  AIRLean.Prove.UniversalSafety.checkUniversalDrfB_sound
  AIRLean.Prove.UniversalSafety.barrierSeparatedB_sound
  AIRLean.Prove.UniversalSafety.checkEpochDrfB_sound
  AIRLean.Prove.UniversalSafety.barrierSeparated_implies_barOrd
  AIRLean.Prove.UniversalSafety.LoopMeasureCert.rank_eq_zero_iff_exited
  AIRLean.Prove.UniversalSafety.checkLoopTerminatesB_wf_decreases
  AIRLean.Prove.UniversalSafety.checkLoopTerminatesB_sound
  AIRLean.Prove.UniversalSafety.checkLoopTerminatesB_terminates_any_init
  AIRLean.Prove.UniversalSafety.checkLoopTerminatesB_no_i32_wrap
  AIRLean.Prove.UniversalSafety.checkTopoOrderB_sound
  AIRLean.Prove.UniversalSafety.isAcyclicCfgB_sound
  AIRLean.Prove.UniversalSafety.acyclicCfg_terminates
  AIRLean.Prove.UniversalSafety.checkFuncLoopMeasuresB_certs_sound
  AIRLean.Prove.UniversalSafety.checkUniversalSafetyB_sound
  AIRLean.Prove.UniversalSafety.analyzeModuleUniversalSafety_safe_sound
  -- Verified GPU kernel optimization rewrite rules & chain verifier
  AIRLean.Prove.VerifiedRewrites.mulPow2ToShl_sound
  AIRLean.Prove.VerifiedRewrites.udivPow2ToLshr_sound
  AIRLean.Prove.VerifiedRewrites.uremPow2ToAnd_sound
  AIRLean.Prove.VerifiedRewrites.fastDivmod32_sound
  AIRLean.Prove.VerifiedRewrites.fmaContraction_sound
  AIRLean.Prove.VerifiedRewrites.treeReductionReassoc_sound
  AIRLean.Prove.VerifiedRewrites.simdShuffleReduction_sound
  AIRLean.Prove.VerifiedRewrites.redundantBarrierElim_sound
  AIRLean.Prove.VerifiedRewrites.redundantBarrierElim_epoch_final_unique
  AIRLean.Prove.VerifiedRewrites.deadStoreElim_sound
  AIRLean.Prove.VerifiedRewrites.loopUnrollK_sound
  AIRLean.Prove.VerifiedRewrites.checkRewriteStepB_sound
  AIRLean.Prove.VerifiedRewrites.checkRewriteCertB_sound
  AIRLean.Prove.VerifiedRewrites.checkRewriteCertB_exact_sound
